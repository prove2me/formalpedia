-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Op.yk_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:49:39.171949+00:00
-- url     : https://prove2.me/submissions/d612fbf7-b3f8-4aed-b9f1-95bb873566e0

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_50.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp
import Theorems.hex_e7.hex_7c.Thm_UpperTheory_ConvolutionTheory_BW_Op_tp_eq
import Theorems.hex_4e.hex_10.Thm_UpperTheory_ConvolutionTheory_BW_Op_deg_le
import Theorems.hex_b7.hex_d5.Thm_UpperTheory_ConvolutionTheory_BW_Op_mono_norm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField MvPolynomial Filter Topology UpperTheory.ConvolutionTheory PositivityTheory.Rg.Fx
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.Op
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  (ev : PR K n →+* (H →L[ℂ] H)) (B : H →L[ℂ] H)
namespace UpperTheory.ConvolutionTheory.BW.Op
theorem _root_.solution (W : H →L[ℂ] H) (G : ℕ → MvPolynomial (Pl K × Fin n) (MvPolynomial (Ix K n) ℂ))
    (s : Finset ((Pl K × Fin n) →₀ ℕ)) (K₀ : ℝ) (hs : ∀ k, (G k).support ⊆ s)
    (hG : ∀ k β, ((G k).coeff β).totalDegree ≤ k ∧ l1 ((G k).coeff β) ≤ K₀ ^ (k + 1) / k.factorial) :
    ∃ c x : ℝ, 0 ≤ c ∧ 1 ≤ x ∧ ∀ k, ‖yk ev B W (G k)‖ ≤ c * (x ^ k / k.factorial) := by
  obtain ⟨D, hD, hb⟩ := mono_norm ev B
  have ht : ∀ (k : ℕ) (p : MvPolynomial (Ix K n) ℂ), p.totalDegree ≤ k → ‖tp ev B p‖ ≤ l1 p * D ^ k := by
    intro k p hp
    rw [tp_eq, l1, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hb α).trans (pow_le_pow_right₀ hD (deg_le hp hα))) (norm_nonneg _)
  set E : ℝ := |K₀| + 1 with hE
  have hE1 : 1 ≤ E := by have := abs_nonneg K₀; linarith
  have hM : 0 ≤ ∑ β ∈ s, ‖ev (monomial β 1) * W‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨E * ∑ β ∈ s, ‖ev (monomial β 1) * W‖, E * D, by positivity, by nlinarith, fun k => ?_⟩
  have h3 : K₀ ^ (k + 1) ≤ E ^ (k + 1) :=
    (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _)
  calc ‖yk ev B W (G k)‖ ≤ ∑ β ∈ (G k).support, E ^ (k + 1) / k.factorial * D ^ k * ‖ev (monomial β 1) * W‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
        rw [mul_assoc]
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((ht k _ (hG k β).1).trans ?_) (norm_nonneg _))
        exact mul_le_mul_of_nonneg_right ((hG k β).2.trans (by gcongr)) (by positivity)
    _ ≤ ∑ β ∈ s, E ^ (k + 1) / k.factorial * D ^ k * ‖ev (monomial β 1) * W‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (hs k) fun _ _ _ => by positivity
    _ = _ := by rw [← Finset.mul_sum, mul_pow]; ring
end UpperTheory.ConvolutionTheory.BW.Op
