-- Prove2me | solution 1 for NRR.AAK.equivariantReference_vertex_lt_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:05:27.173843+00:00
-- url     : https://prove2.me/submissions/64e4a5b9-ef43-48cd-9fea-608e86695870

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.AAK
open scoped BigOperators
open FoxNeuwirthOrderComplex
variable {p : Nat}
namespace NRR.AAK
theorem _root_.solution
    (hp : Nat.Prime p) (c : BarredPermutation p) (i : Fin p) :
    |(equivariantReferenceCoordinateMap hp).vertexValue c i| <
      equivariantReferenceAbsBound hp := by
  unfold equivariantReferenceAbsBound
  have hinner : |(equivariantReferenceCoordinateMap hp).vertexValue c i| ≤
      ∑ i' : Fin p, |(equivariantReferenceCoordinateMap hp).vertexValue c i'| := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun i' : Fin p =>
        |(equivariantReferenceCoordinateMap hp).vertexValue c i'|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have houter :
      (∑ i' : Fin p, |(equivariantReferenceCoordinateMap hp).vertexValue c i'|) ≤
        ∑ c' : BarredPermutation p,
          ∑ i' : Fin p,
            |(equivariantReferenceCoordinateMap hp).vertexValue c' i'| := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun c' : BarredPermutation p =>
        ∑ i' : Fin p,
          |(equivariantReferenceCoordinateMap hp).vertexValue c' i'|)
      (fun c' _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
      (Finset.mem_univ c)
  have hle := hinner.trans houter
  linarith
end NRR.AAK
