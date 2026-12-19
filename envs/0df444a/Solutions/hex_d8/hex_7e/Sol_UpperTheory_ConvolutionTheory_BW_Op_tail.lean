-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Op.tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:38:46.56174+00:00
-- url     : https://prove2.me/submissions/df926b6d-f92c-4228-baff-487ed1e227bd

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_50.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_KillOp
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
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
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [CompleteSpace V] (y : ℕ → V) (c x : ℝ) (hc : 0 ≤ c) (hx : 1 ≤ x)
    (h : ∀ k, ‖y k‖ ≤ c * (x ^ k / k.factorial)) (M : ℝ) (hM : 0 ≤ M) :
    Summable y ∧ ∃ C' : ℝ, ∀ d : ℕ, ‖∑ k ∈ Finset.range (d + 1), y k - ∑' k, y k‖ * M ≤ C' ^ (d + 1) / d.factorial := by
  have hs := Real.summable_pow_div_factorial x
  have hy : Summable y := Summable.of_norm_bounded (hs.mul_left c) h
  have hs0 : 0 ≤ ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := tsum_nonneg fun _ => by positivity
  set e := ∑' k : ℕ, x ^ k / (k.factorial : ℝ) with he
  refine ⟨hy, (c * e * M + 1) * x, fun d => ?_⟩
  rw [← hy.sum_add_tsum_nat_add (d + 1), sub_add_cancel_left, norm_neg]
  have h1 : ‖∑' k, y (k + (d + 1))‖ ≤ c * (x ^ (d + 1) / d.factorial) * e := by
    refine tsum_of_norm_bounded (hs.hasSum.mul_left _) fun k => (h _).trans ?_
    rw [mul_assoc, div_mul_div_comm, ← pow_add, add_comm k]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) hc
    have := (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add d k)).trans
      (Nat.factorial_le (show d + k ≤ d + 1 + k by omega))
    exact_mod_cast this
  have h0 : 0 ≤ c * e * M := by positivity
  have h7 : c * e * M ≤ (c * e * M + 1) ^ (d + 1) :=
    (by linarith : c * e * M ≤ c * e * M + 1).trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero d))
  calc _ ≤ c * (x ^ (d + 1) / d.factorial) * e * M := mul_le_mul_of_nonneg_right h1 hM
    _ = c * e * M * x ^ (d + 1) / d.factorial := by ring
    _ ≤ (c * e * M + 1) ^ (d + 1) * x ^ (d + 1) / d.factorial := by gcongr
    _ = _ := by rw [mul_pow]
end UpperTheory.ConvolutionTheory.BW.Op
