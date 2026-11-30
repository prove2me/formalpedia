-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.affineSubdiv_face_last_eq_boundary_subdiv_of_faceData
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:55.171852+00:00
-- url     : https://prove2.me/submissions/5be4e6d1-8118-4c37-8be9-192ecd3382d5

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Theorems.hex_5c.hex_44.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_castSucc_eq_map_of_prefix
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply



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
theorem _root_.solution {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2)))
    (ι : Fin (n + 1) → Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hιρ : ∀ t : Fin (n + 1), ι (ρ t) = π (Fin.castSucc t))
    (x : Delta (n + 1)) (y : Delta n)
    (hxlast : x ⟨n + 1, by omega⟩ = 0)
    (hy : ∀ k : Fin (n + 1), y k = x (Fin.castSucc k)) :
    affineSubdivMap (n + 1) π x
      = stdSimplex.map (S := ℝ) ι (affineSubdivMap n ρ y) := by
  classical
  ext j;
  simp +decide [ *, affineSubdivMap_apply, FunOnFinite.linearMap_apply_apply, stdSimplex.map_coe ];
  rw [ Fin.sum_univ_castSucc ];
  simp +decide [ ← hy, prefixBarycenter_castSucc_eq_map_of_prefix π ι ρ hιρ ];
  simp +decide [ Finset.sum_filter, Finset.mul_sum _ _ _, mul_comm, FunOnFinite.linearMap_apply_apply ];
  rw [ Finset.sum_comm ];
  simp +decide [ Finset.sum_ite ];
  exact Or.inl hxlast
end SphereOddDegree.AffineBarycentricSubdivision
