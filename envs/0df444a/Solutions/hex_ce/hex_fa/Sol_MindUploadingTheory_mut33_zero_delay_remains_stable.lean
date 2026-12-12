-- Prove2me | solution 1 for MindUploadingTheory.mut33_zero_delay_remains_stable
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:05:51.274292+00:00
-- url     : https://prove2.me/submissions/98270455-f6ec-429f-82cd-240acb0b7a8b

import Definitions.hex_91.hex_e1.Def_MUT_DelaySynchronization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open scoped BigOperators
open Set Filter
open MindUploadingTheory

theorem solution (a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    MUT_DelayExponentiallyStable (k*a) 0 ∧
    ∀ x : ℝ → ℝ, MUT_ScalarDelaySolution (k*a) 0 x →
      ∀ t : ℝ, 0 ≤ t → x t = x 0*Real.exp (-(k*a)*t) := by
  have sol : ∀ x : ℝ → ℝ, MUT_ScalarDelaySolution (k*a) 0 x →
      ∀ t : ℝ, 0 ≤ t → x t = x 0*Real.exp (-(k*a)*t) := by
    intro x hx t ht
    obtain ⟨hc, hd⟩ := hx
    rcases eq_or_lt_of_le ht with h0 | hpos
    · subst h0; simp
    set g : ℝ → ℝ := fun s => x s * Real.exp ((k*a)*s) with hg
    have gc : ContinuousOn g (Set.Icc 0 t) := by
      apply ContinuousOn.mul
      · exact hc.mono (by intro s hs; simp only [neg_zero, Set.mem_Ici]; exact hs.1)
      · fun_prop
    have gd : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g 0 s := by
      intro s hs
      have h1 := hd s hs.1
      simp only [sub_zero] at h1
      have h2 : HasDerivAt (fun s => Real.exp ((k*a)*s)) (Real.exp ((k*a)*s) * (k*a)) s := by
        have := ((hasDerivAt_id s).const_mul (k*a)).exp
        simpa using this
      have e : (0:ℝ) = -(k * a) * x s * Real.exp (k * a * s) + x s * (Real.exp (k * a * s) * (k * a)) := by ring
      rw [hg, e]; exact h1.mul h2
    obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope g (fun _ => (0:ℝ)) hpos gc gd
    have : g t = g 0 := by
      have hne : t - 0 ≠ 0 := by linarith
      field_simp at hcd; linarith
    simp only [hg, mul_zero, Real.exp_zero, mul_one] at this
    have he : Real.exp (-(k*a)*t) * Real.exp ((k*a)*t) = 1 := by
      rw [← Real.exp_add]; simp
    calc x t = x t * Real.exp ((k*a)*t) * Real.exp (-(k*a)*t) := by
            rw [mul_assoc, mul_comm (Real.exp _) (Real.exp _), he, mul_one]
      _ = x 0 * Real.exp (-(k*a)*t) := by rw [this]
  refine ⟨⟨1, k*a, one_pos, mul_pos hk ha, ?_⟩, sol⟩
  intro x hx H hH hb t ht
  rw [sol x hx t ht, abs_mul, Real.abs_exp]
  have h0 : |x 0| ≤ H := hb 0 (by simp)
  have := Real.exp_pos (-(k*a)*t)
  nlinarith


