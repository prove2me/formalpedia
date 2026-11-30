-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.cofaceTop_apply_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:25:32.416038+00:00
-- url     : https://prove2.me/submissions/3094ca9e-8e96-4772-a47c-0d972dbc1980

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation

set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution (n : ℕ) (k : Fin (n + 2)) (y : Delta n) :
    (cofaceTop n k y : Fin (n + 2) → ℝ) k = 0 := by
  show (stdSimplex.map (S := ℝ) (Fin.succAbove k) y : Fin (n + 2) → ℝ) k = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro x hx
  exact (Fin.succAbove_ne k x (Finset.mem_filter.mp hx).2).elim
end SphereOddDegree.AffineBarycentricSubdivision
