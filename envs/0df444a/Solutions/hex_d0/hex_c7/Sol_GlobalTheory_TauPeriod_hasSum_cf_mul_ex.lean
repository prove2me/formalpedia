-- Prove2me | solution 1 for GlobalTheory.TauPeriod.hasSum_cf_mul_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:23:50.598869+00:00
-- url     : https://prove2.me/submissions/f8149616-5b2d-42c9-b08b-98028e01fedf

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_ed.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumFourierSeriesOfExpDecay
import Theorems.hex_42.hex_39.Thm_GlobalTheory_TauPeriod_hasSum_cube_fourier_of_summable
import Theorems.hex_a9.hex_92.Thm_GlobalTheory_TauPeriod_cf_translate
import Theorems.hex_b4.hex_88.Thm_GlobalTheory_TauPeriod_ex_add
import Theorems.hex_4f.hex_e5.Thm_GlobalTheory_TauPeriod_norm_ex
import Theorems.hex_62.hex_c5.Thm_GlobalTheory_TauPeriod_summable_exp_neg_l1Norm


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
theorem _root_.solution {g : ℕ} (f : (Fin g → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hper : ∀ (j : Fin g) z, f (z + Pi.single j 1) = f z)
    (hdec : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n : Fin g → ℤ,
      ‖cf f n‖ ≤ M * Real.exp (-(2 * π * R) * l1 n)) (z : Fin g → ℂ) :
    HasSum (fun n : Fin g → ℤ => cf f n * ex n z) (f z) := by
  set w : Fin g → ℂ := fun i => I * ((z i).im : ℂ) with hw
  set A : (Fin g → ℝ) → ℂ := fun x => f ((fun i => (x i : ℂ)) + w) with hAdef
  have hcA : Continuous A := by
    have := hf.continuous
    fun_prop
  have hperA : ∀ (i : Fin g) x, A (x + Pi.single i 1) = A x := fun i x => by
    simp only [hAdef]
    rw [← hper i ((fun i => (x i : ℂ)) + w)]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj]
  have hcoef : ∀ m : Fin g → ℤ, (∫ x in Set.Icc (0 : Fin g → ℝ) 1,
      A x * cexp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * (x i : ℂ))) = ex m w * cf f m := by
    intro m
    rw [← cf_translate f hf hper m w]
    rfl
  set S : ℝ := ∑ i, |(z i).im| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨M, hM⟩ := hdec (S + 1) (by linarith)
  have hbound : ∀ m : Fin g → ℤ, ‖ex m w * cf f m‖ ≤ M * Real.exp (-(2 * π) * l1 m) := by
    intro m
    rw [norm_mul, norm_ex]
    have hwim : ∀ i, (w i).im = (z i).im := fun i => by simp [hw]
    have key : -(2 * π) * ∑ i, (m i : ℝ) * (w i).im ≤ (2 * π) * (S * l1 m) := by
      have h1 : -∑ i, (m i : ℝ) * (w i).im ≤ S * l1 m := by
        rw [← Finset.sum_neg_distrib, l1, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hwim]
        have ha : |(z i).im| ≤ S :=
          Finset.single_le_sum (f := fun j => |(z j).im|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ i)
        calc -((m i : ℝ) * (z i).im) ≤ |(m i : ℝ) * (z i).im| := neg_le_abs _
          _ = |(m i : ℝ)| * |(z i).im| := abs_mul _ _
          _ ≤ |(m i : ℝ)| * S := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
          _ = S * |(m i : ℝ)| := mul_comm _ _
      nlinarith [Real.pi_pos]
    have hcf := hM m
    calc Real.exp (-(2 * π) * ∑ i, (m i : ℝ) * (w i).im) * ‖cf f m‖
        ≤ Real.exp ((2 * π) * (S * l1 m)) * (M * Real.exp (-(2 * π * (S + 1)) * l1 m)) :=
          mul_le_mul (Real.exp_le_exp.2 key) hcf (norm_nonneg _) (Real.exp_pos _).le
      _ = M * Real.exp (-(2 * π) * l1 m) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  have hsA : Summable fun m : Fin g → ℤ => ∫ x in Set.Icc (0 : Fin g → ℝ) 1,
      A x * cexp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * (x i : ℂ)) := by
    simp only [hcoef]
    refine Summable.of_norm_bounded ?_ hbound
    exact (summable_exp_neg_l1Norm (by positivity : (0 : ℝ) < 2 * π)).mul_left M
  have h := hasSum_cube_fourier_of_summable hcA hperA hsA (fun i => (z i).re)
  simp only [hcoef] at h
  have hz : (fun i => (((z i).re : ℝ) : ℂ)) + w = z := by
    funext i
    simp only [Pi.add_apply, hw]
    rw [mul_comm]
    exact Complex.re_add_im (z i)
  have hA : A (fun i => (z i).re) = f z := by
    simp only [hAdef]
    rw [hz]
  rw [hA] at h
  refine h.congr_fun fun m => ?_
  have he : ex m z = ex m (fun i => (((z i).re : ℝ) : ℂ)) * ex m w := by
    rw [← ex_add, hz]
  rw [he]
  simp only [ex]
  ring
end GlobalTheory.TauPeriod
