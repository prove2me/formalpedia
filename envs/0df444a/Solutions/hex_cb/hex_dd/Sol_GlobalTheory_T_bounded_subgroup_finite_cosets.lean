-- Prove2me | solution 1 for GlobalTheory.T.bounded_subgroup_finite_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:04:17.993484+00:00
-- url     : https://prove2.me/submissions/3f58364a-fd12-404e-ac98-fc98ae639183

import Mathlib
import Definitions.hex_11.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSubgroupFiniteCosets
import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSubgroupFiniteCosetsStatement
import Theorems.hex_0c.hex_79.Thm_GlobalTheory_LKLoc_exists_finset_inv_mul_mem_KintK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] L →
    ∀ (n : ℕ) (B : Subgroup (GL (Fin n) L)) (c : ℝ),
      (∀ z ∈ B, ∀ i j, ‖((((z : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j : L) : PadicAlgCl p)‖ ≤ c) →
      ∃ T : Finset (GL (Fin n) L), (∀ t ∈ T, t ∈ B) ∧ ∀ z ∈ B, ∃ t ∈ T, t⁻¹ * z ∈ GlobalTheory.LKLoc.KintK p L n := by
  first | (exact @GlobalTheory.LKLoc.exists_finset_inv_mul_mem_KintK) | (exact GlobalTheory.LKLoc.exists_finset_inv_mul_mem_KintK) | (intros; apply GlobalTheory.LKLoc.exists_finset_inv_mul_mem_KintK <;> assumption)
end _root_.GlobalTheory.T
