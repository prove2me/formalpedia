-- Prove2me | solution 1 for GlobalTheory.TauPeriod.exists_entry_mulVec_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:46.191252+00:00
-- url     : https://prove2.me/submissions/0098fe65-f429-4b42-950b-6e3c250f554a

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_46.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod
namespace GlobalTheory.TauPeriod
theorem _root_.solution {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (hA : IsUnit A.det) :
    ∃ c > 0, ∀ v : Fin g → ℝ, v ≠ 0 → ∃ k, c * ‖v‖ ≤ |(A *ᵥ v) k| := by
  set S : ℝ := ∑ j, ∑ k, |A⁻¹ j k| + 1 with hSdef
  have hS0 : 0 ≤ ∑ j, ∑ k, |A⁻¹ j k| := by positivity
  have hS : 0 < S := by linarith
  refine ⟨1 / S, by positivity, fun v hv => ?_⟩
  by_contra hne
  push_neg at hne
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hinv : A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
  have : ‖v‖ < ‖v‖ := by
    refine (pi_norm_lt_iff hpos).2 fun j => ?_
    rw [Real.norm_eq_abs]
    have hrow : ∑ k, |A⁻¹ j k| ≤ S - 1 := by
      rw [hSdef, add_sub_cancel_right]
      exact Finset.single_le_sum (f := fun j => ∑ k, |A⁻¹ j k|)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    calc |v j| = |∑ k, A⁻¹ j k * (A *ᵥ v) k| := by
          conv_lhs => rw [← hinv]
          rfl
      _ ≤ ∑ k, |A⁻¹ j k * (A *ᵥ v) k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |A⁻¹ j k| * (1 / S * ‖v‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hne k).le (abs_nonneg _)
      _ = (∑ k, |A⁻¹ j k|) * (1 / S * ‖v‖) := by rw [Finset.sum_mul]
      _ ≤ (S - 1) * (1 / S * ‖v‖) := by
          exact mul_le_mul_of_nonneg_right hrow (by positivity)
      _ < ‖v‖ := by
          rw [show (S - 1) * (1 / S * ‖v‖) = ‖v‖ - ‖v‖ / S by field_simp]
          have : 0 < ‖v‖ / S := by positivity
          linarith
  exact lt_irrefl _ this
end GlobalTheory.TauPeriod
