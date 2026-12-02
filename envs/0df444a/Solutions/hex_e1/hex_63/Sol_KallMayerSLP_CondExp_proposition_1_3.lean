-- Prove2me | solution 1 for KallMayerSLP.CondExp.proposition_1_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:56:28.847167+00:00
-- url     : https://prove2.me/submissions/649b5bf8-06da-42be-90b9-a2841a292bf3

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn

set_option autoImplicit false

private theorem logconcave_characterization
    {n : ℕ} (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x ∈ C, 0 ≤ f x) :
    (∀ x ∈ C, ∀ y ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f x ^ a * f y ^ b ≤ f (a • x + b • y)) ↔
      Convex ℝ {x | x ∈ C ∧ 0 < f x} ∧
        ConcaveOn ℝ {x | x ∈ C ∧ 0 < f x} (fun x => Real.log (f x)) := by
  constructor
  · intro h
    have hcpos : Convex ℝ {x | x ∈ C ∧ 0 < f x} := by
      intro x hx y hy a b ha hb hab
      refine ⟨hC hx.1 hy.1 ha hb hab, ?_⟩
      exact lt_of_lt_of_le
        (mul_pos (Real.rpow_pos_of_pos hx.2 a) (Real.rpow_pos_of_pos hy.2 b))
        (h x hx.1 y hy.1 a b ha hb hab)
    refine ⟨hcpos, hcpos, ?_⟩
    intro x hx y hy a b ha hb hab
    have hprod := h x hx.1 y hy.1 a b ha hb hab
    have hlog := Real.log_le_log
      (mul_pos (Real.rpow_pos_of_pos hx.2 a) (Real.rpow_pos_of_pos hy.2 b)) hprod
    simpa only [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hx.2 a))
      (ne_of_gt (Real.rpow_pos_of_pos hy.2 b)), Real.log_rpow hx.2,
      Real.log_rpow hy.2, smul_eq_mul] using hlog
  · rintro ⟨hcpos, hlog⟩ x hx y hy a b ha hb hab
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      simp [hb1]
    by_cases hb0 : b = 0
    · subst b
      have ha1 : a = 1 := by linarith
      simp [ha1]
    by_cases hx0 : f x = 0
    · rw [hx0, Real.zero_rpow ha0, zero_mul]
      exact hf _ (hC hx hy ha hb hab)
    by_cases hy0 : f y = 0
    · rw [hy0, Real.zero_rpow hb0, mul_zero]
      exact hf _ (hC hx hy ha hb hab)
    have hxp : 0 < f x := lt_of_le_of_ne (hf x hx) (Ne.symm hx0)
    have hyp : 0 < f y := lt_of_le_of_ne (hf y hy) (Ne.symm hy0)
    apply (Real.log_le_log_iff
      (mul_pos (Real.rpow_pos_of_pos hxp a) (Real.rpow_pos_of_pos hyp b))
      (hcpos ⟨hx,hxp⟩ ⟨hy,hyp⟩ ha hb hab).2).mp
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hxp a))
      (ne_of_gt (Real.rpow_pos_of_pos hyp b)), Real.log_rpow hxp, Real.log_rpow hyp]
    exact hlog.2 ⟨hx,hxp⟩ ⟨hy,hyp⟩ ha hb hab


theorem solution {n : ℕ} (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x ∈ C, 0 ≤ f x) :
    ConvexOptimization.LogConcaveOn C f ↔
      Convex ℝ {x | x ∈ C ∧ 0 < f x} ∧
        ConcaveOn ℝ {x | x ∈ C ∧ 0 < f x} (fun x => Real.log (f x)) := by
  constructor
  · intro h
    exact (logconcave_characterization C hC f hf).mp h.2
  · intro h
    exact ⟨hf, (logconcave_characterization C hC f hf).mpr h⟩
