-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.localVertexValue_eq_of_vertex_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:45.294846+00:00
-- url     : https://prove2.me/submissions/51839ce2-e79c-411d-9558-284a080c5bc2

import Definitions.hex_31.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismCharts
import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Theorems.hex_85.hex_e4.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismVertexParameters_sampleVertex_eq_of_vertex_eq

set_option autoImplicit true
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
open EquivariantCoordinateHomotopy
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L)
    {q q' : PrismCell hp N L} {i i' : Fin (p + 1)}
    (h : SubdivisionPrismCharts.vertex hp N L q i =
      SubdivisionPrismCharts.vertex hp N L q' i') :
    localVertexValue hp N L a q i = localVertexValue hp N L a q' i' := by
  unfold localVertexValue
  rw [sampleVertex_eq_of_vertex_eq hp N L h]
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
