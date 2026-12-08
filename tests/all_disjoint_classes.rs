//! horned-owl 1.4 did not read `owl:AllDisjointClasses` from RDF/XML, so a class below
//! two of the members was not found unsatisfiable.

use whelk::read_input;
use whelk::whelk::model::BOTTOM;
use whelk::whelk::owl::translate_ontology;
use whelk::whelk::reasoner::assert;

const ONTOLOGY: &str = r##"<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#" xmlns:owl="http://www.w3.org/2002/07/owl#" xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#" xml:base="http://example.org/o">
  <owl:Ontology rdf:about="http://example.org/o"/>
  <owl:Class rdf:about="#A"/>
  <owl:Class rdf:about="#B"/>
  <owl:Class rdf:about="#C"/>
  <owl:Class rdf:about="#D">
    <rdfs:subClassOf rdf:resource="#A"/>
    <rdfs:subClassOf rdf:resource="#B"/>
  </owl:Class>
  <rdf:Description>
    <rdf:type rdf:resource="http://www.w3.org/2002/07/owl#AllDisjointClasses"/>
    <owl:members rdf:parseType="Collection">
      <rdf:Description rdf:about="#A"/>
      <rdf:Description rdf:about="#B"/>
      <rdf:Description rdf:about="#C"/>
    </owl:members>
  </rdf:Description>
</rdf:RDF>
"##;

#[test]
fn all_disjoint_classes_is_read() {
    let path = std::env::temp_dir().join(format!("whelk-all-disjoint-{}.owl", std::process::id()));
    std::fs::write(&path, ONTOLOGY).unwrap();
    let ontology = read_input(&path).unwrap();
    std::fs::remove_file(&path).unwrap();

    let whelk = assert(&translate_ontology(&ontology));
    assert!(whelk.named_subsumptions().iter().any(|(sub, sup)| sub.to_string() == "http://example.org/o#D" && sup.to_string() == BOTTOM));
}
