-- Prove2me | solution 1 for GlobalTheory.PsiBound.weighted_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:35:27.242129+00:00
-- url     : https://prove2.me/submissions/a1310239-5d17-4023-9f95-347b87d35b25

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLeadMinorDecay
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_5f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsURepOnOfIsTau

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Dec.FormF
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.PsiBound
namespace GlobalTheory.PsiBound
theorem _root_.solution {α : Type*} [MeasurableSpace α] (μ : Measure α) (d : ℕ) (φ a b : α → ℂ)
    (M U V : ℝ) (hM : 0 ≤ M) (hU : 0 ≤ U) (hV : 0 ≤ V) (hφ : ∀ x, ‖φ x‖ ≤ M)
    (i1 : Integrable (fun x => ‖a x‖ ^ 2) μ) (i2 : Integrable (fun x => ‖b x‖ ^ 2) μ)
    (ha : (d : ℝ) * ∫ x, ‖a x‖ ^ 2 ∂μ = V ^ 2) (hb : (d : ℝ) * ∫ x, ‖b x‖ ^ 2 ∂μ = U ^ 2) :
    ‖(d : ℂ) * ∫ x, φ x * (a x * b x) ∂μ‖ ≤ M * U * V := by
  have key : ∀ t : ℝ, 0 < t →
      ‖(d : ℂ) * ∫ x, φ x * (a x * b x) ∂μ‖ ≤ M * (t / 2) * V ^ 2 + M * (1 / (2 * t)) * U ^ 2 := by
    intro t ht
    have hbd := norm_integral_le_of_norm_le (μ := μ) (f := fun x => φ x * (a x * b x))
      (g := fun x => M * (t / 2) * ‖a x‖ ^ 2 + M * (1 / (2 * t)) * ‖b x‖ ^ 2)
      ((i1.const_mul _).add (i2.const_mul _)) (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul]
        have hab : ‖a x‖ * ‖b x‖ ≤ t / 2 * ‖a x‖ ^ 2 + 1 / (2 * t) * ‖b x‖ ^ 2 := by
          have : t / 2 * ‖a x‖ ^ 2 + 1 / (2 * t) * ‖b x‖ ^ 2 - ‖a x‖ * ‖b x‖ =
              (t * ‖a x‖ - ‖b x‖) ^ 2 / (2 * t) := by
            field_simp; ring
          have h2 : 0 ≤ (t * ‖a x‖ - ‖b x‖) ^ 2 / (2 * t) := by positivity
          linarith
        calc _ ≤ M * (t / 2 * ‖a x‖ ^ 2 + 1 / (2 * t) * ‖b x‖ ^ 2) :=
              mul_le_mul (hφ x) hab (by positivity) hM
          _ = _ := by ring)
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at hbd
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hbd (Nat.cast_nonneg d)).trans (le_of_eq ?_)
    rw [mul_add, mul_left_comm, ha, mul_left_comm (d : ℝ), hb]
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨δ, hδ, hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ M * (U + V) * δ ≤ e :=
    ⟨e / (M * (U + V) + 1), by positivity, by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith⟩
  refine (key ((U + δ) / (V + δ)) (by positivity)).trans ?_
  have h1 : (U + δ) / (V + δ) / 2 * V ^ 2 ≤ (U + δ) * V / 2 := by
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (U + δ) * V * δ := by positivity
    nlinarith
  have h2 : 1 / (2 * ((U + δ) / (V + δ))) * U ^ 2 ≤ (V + δ) * U / 2 := by
    have : 1 / (2 * ((U + δ) / (V + δ))) * U ^ 2 = (V + δ) * U ^ 2 / (2 * (U + δ)) := by
      field_simp
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (V + δ) * U * δ := by positivity
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hM
  have h4 : 0 ≤ M * (U + V) * δ := by positivity
  nlinarith
end GlobalTheory.PsiBound
