-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.third_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:23:07.349561+00:00
-- url     : https://prove2.me/submissions/75efeda9-d319-4068-a71a-e4311b617e1a

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_fd.hex_c6.Thm_GlobalTheory_MomOne_TorsionReduction_norm_mul_le_of_mem
import Theorems.hex_f5.hex_fd.Thm_GlobalTheory_MomOne_TorsionReduction_quad_le
import Theorems.hex_a3.hex_2b.Thm_GlobalTheory_TorsionIntegral_norm_add_eq_of_lt
import Theorems.hex_07.hex_74.Thm_GlobalTheory_TorsionIntegral_norm_sum_three_le
import Theorems.hex_e1.hex_d5.Thm_GlobalTheory_TorsionIntegral_norm_two_le
import Theorems.hex_b3.hex_ed.Thm_GlobalTheory_UltrametricLineBounds_norm_two_le
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_56.hex_33.Thm_P2M_GlobalTheory_TorsionIntegral_norm_sub_le_max__e2b2ab2c4519
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.MomOne.TorsionReduction
theorem _root_.solution {a₁ a₂ a₃ a₄ a₆ x₁ x₂ x₃ l n : K} (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1)
    (h₃ : ‖a₃‖ ≤ 1) (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1)
    (e1 : x₁ + x₂ + x₃ = l ^ 2 + a₁ * l - a₂)
    (e2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a₄ - 2 * l * n - a₁ * n - a₃ * l)
    (e3 : x₁ * x₂ * x₃ = n ^ 2 + a₃ * n - a₆) (h12 : ‖x₂‖ ≤ ‖x₁‖) (h2 : 1 < ‖x₂‖) :
    ‖x₂‖ ≤ ‖x₃‖ := by
  by_contra hc
  push Not at hc
  set a := ‖x₁‖ with ha
  set b := ‖x₂‖ with hb
  set c := ‖x₃‖ with hc'
  have c0 : 0 ≤ c := norm_nonneg _
  have hl : ‖l‖ ^ 2 ≤ a := by
    refine quad_le (b := a₁) (r := x₁ + x₂ + x₃ + a₂) (by linear_combination -e1)
      ((pow_le_one₀ (norm_nonneg _) h₁).trans (by linarith)) ?_
    refine (norm_add_le_max _ _).trans (max_le ?_ (by linarith))
    exact (norm_sum_three_le _ _ _).trans (max_le (max_le le_rfl h12) (by linarith))
  have hn : ‖n‖ ^ 2 ≤ max (a * b * c) 1 := by
    refine quad_le (b := a₃) (r := x₁ * x₂ * x₃ + a₆) (by linear_combination -e3)
      ((pow_le_one₀ (norm_nonneg _) h₃).trans (le_max_right _ _)) ?_
    refine (norm_add_le_max _ _).trans (max_le_max ?_ h₆)
    rw [norm_mul, norm_mul]
  obtain ⟨L, L1, Ll, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ ‖l‖ ≤ L ∧ L ^ 2 ≤ a := by
    rcases le_total ‖l‖ 1 with h | h
    · exact ⟨1, le_rfl, h, by linarith⟩
    · exact ⟨_, h, le_rfl, hl⟩
  obtain ⟨N, N1, Nn, hN⟩ : ∃ N : ℝ, 1 ≤ N ∧ ‖n‖ ≤ N ∧ N ^ 2 ≤ max (a * b * c) 1 := by
    rcases le_total ‖n‖ 1 with h | h
    · exact ⟨1, le_rfl, h, by simp⟩
    · exact ⟨_, h, le_rfl, hn⟩
  have hab : a * b ≤ L * N := by
    have h1 : ‖x₁ * x₂ + x₁ * x₃ + x₂ * x₃‖ = a * b := by
      rw [add_assoc, norm_add_eq_of_lt, norm_mul]
      refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul, norm_mul] <;>
        nlinarith
    have t1 : ‖l * n * 2‖ ≤ ‖l * n‖ := norm_mul_le_of_mem norm_two_le
    have t2 : ‖n * a₁‖ ≤ ‖n‖ := norm_mul_le_of_mem h₁
    have t3 : ‖l * a₃‖ ≤ ‖l‖ := norm_mul_le_of_mem h₃
    have t4 : ‖l * n‖ ≤ L * N := by rw [norm_mul]; gcongr
    rw [← h1, e2, show a₄ - 2 * l * n - a₁ * n - a₃ * l = a₄ - (l * n * 2 + n * a₁ + l * a₃) by ring]
    refine (norm_sub_le_max' _ _).trans (max_le (by nlinarith) ?_)
    refine (norm_sum_three_le _ _ _).trans (max_le (max_le ?_ ?_) ?_) <;> nlinarith
  have hab1 : 1 < a * b := by nlinarith
  have h4 : (a * b) ^ 2 ≤ a * max (a * b * c) 1 := by
    calc (a * b) ^ 2 ≤ (L * N) ^ 2 := by gcongr
      _ = L ^ 2 * N ^ 2 := by ring
      _ ≤ _ := by gcongr
  have a0 : 0 < a := by linarith
  have h5 : max (a * b * c) 1 < a * b * b := by
    refine max_lt ?_ ?_
    · exact mul_lt_mul_of_pos_left hc (by linarith)
    · nlinarith
  have := mul_lt_mul_of_pos_left h5 a0
  nlinarith
end GlobalTheory.MomOne.TorsionReduction
