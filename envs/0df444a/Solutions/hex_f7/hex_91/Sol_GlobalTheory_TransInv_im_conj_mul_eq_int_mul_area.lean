-- Prove2me | solution 1 for GlobalTheory.TransInv.im_conj_mul_eq_int_mul_area
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:44:36.472071+00:00
-- url     : https://prove2.me/submissions/1f03eca6-5606-48af-aa93-a12a7b92f49a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImConjMulEqIntMulArea
import Theorems.hex_2e.hex_c0.Thm_GlobalTheory_TransInv_im_conj_mul_ne_zero
import Theorems.hex_e6.hex_8d.Thm_GlobalTheory_TransInv_im_conj_mul_mem
import Theorems.hex_31.hex_78.Thm_GlobalTheory_TransInv_area_closure_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.TransInv
namespace GlobalTheory.TransInv
theorem _root_.solution {Λ : AddSubgroup ℂ}
    (hΛ : ∃ w₁ w₂ : ℂ, LinearIndependent ℝ ![w₁, w₂] ∧ Λ = AddSubgroup.closure {w₁, w₂}) :
    0 < area Λ ∧ ∀ u ∈ Λ, ∀ v ∈ Λ, ∃ k : ℤ, ((starRingEnd ℂ) u * v).im = k * area Λ := by
  obtain ⟨w₁, w₂, h, rfl⟩ := hΛ
  rw [area_closure_pair h]
  refine ⟨abs_pos.2 (im_conj_mul_ne_zero h), fun u hu v hv => ?_⟩
  obtain ⟨k, hk⟩ := im_conj_mul_mem hu hv
  rcases abs_cases ((starRingEnd ℂ) w₁ * w₂).im with h1 | h1
  · exact ⟨k, by rw [hk, h1.1]⟩
  · exact ⟨-k, by rw [hk, h1.1]; push_cast; ring⟩
end GlobalTheory.TransInv
