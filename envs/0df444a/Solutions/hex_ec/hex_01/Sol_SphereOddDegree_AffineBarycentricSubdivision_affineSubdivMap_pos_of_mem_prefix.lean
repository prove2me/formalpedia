-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_pos_of_mem_prefix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:33:04.630133+00:00
-- url     : https://prove2.me/submissions/19cb405d-7153-40bb-b43c-673687d1e446

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Theorems.hex_f7.hex_3c.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_ge_cut_of_mem_prefix
import Theorems.hex_df.hex_90.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_cut_pos

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (x : Delta n) (r j : Fin (n + 1))
    (hr : 0 < x r) (hj : j ∈ prefixSet n pi r) :
    0 < affineSubdivMap n pi x j := by
  exact lt_of_lt_of_le
    (affineSubdivMap_cut_pos n pi x r hr)
    (affineSubdivMap_ge_cut_of_mem_prefix n pi x r j hj)
end SphereOddDegree.AffineBarycentricSubdivision
