-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.primitiveJumpLipschitzBand
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:44:38.275259+00:00
-- url     : https://prove2.me/submissions/a2ed717b-b715-480c-a600-dfd42ace7e3c

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Set Filter AvramDividend.Classical
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (A U : ℝ → ℝ) (l u δ C₀ : ℝ)
    (hl : 0 < l) (hlu : l ≤ u) (hδ : 0 < δ) (hδl : δ < l) (hδ1 : δ ≤ 1) (hC₀ : 0 ≤ C₀)
    (K N : ℝ≥0)
    (hUL : LipschitzOnWith K U (Iic u)) (hAL : LipschitzOnWith N A (Icc l u))
    (hU : ∀ t > 0, HasDerivAt U (A t) t)
    (hA : ∀ t > 0, HasDerivAt A (deriv A t) t)
    (hEnv : ∀ t ∈ Icc l u, ∀ z < 0,
      ‖SpectrallyNegativeLevy.generatorIntegrand A t z‖ ≤ C₀*min 1 (z^2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z < 0, LipschitzOnWith (Real.nnabs (C*min 1 (z^2)))
      (fun t => SpectrallyNegativeLevy.generatorIntegrand U t z) (Icc l u) := by
  let C := max C₀ ((2*(K:ℝ)+(N:ℝ))/δ^2)
  have hc : 0 ≤ C := hC₀.trans (le_max_left _ _)
  refine ⟨C,hc,?_⟩
  intro z hz
  let J := SpectrallyNegativeLevy.generatorIntegrand
  let e := min 1 (z^2)
  have he : 0 ≤ e := le_min zero_le_one (sq_nonneg _)
  have hk : (Real.nnabs (C*e) : ℝ) = C*e := by
    rw [Real.coe_nnabs,abs_of_nonneg (mul_nonneg hc he)]
  by_cases hs : |z| ≤ δ
  · have hd (t : ℝ) (ht : t ∈ Icc l u) : HasDerivAt (fun y => J U y z) (J A t z) t := by
      have htl : 0 < t := hl.trans_le ht.1
      have hz0 : 0 < t+z := by linarith [neg_abs_le z,ht.1]
      have hShift : HasDerivAt (fun y => U (y+z)) (A (t+z)) t := by
        have H := (hU (t+z) hz0).comp t ((hasDerivAt_id t).add_const z)
        simpa [Function.comp_def,id_eq,mul_one] using H
      have hU1 : HasDerivAt (deriv U) (deriv A t) t := by
        apply (hA t htl).congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds htl] with y hy
        exact (hU y hy).deriv
      exact (hShift.sub (hU t htl)).sub
        ((hU1.mul_const z).mul_const ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) z))
    apply (convex_Icc l u).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt)
    intro t ht
    rw [← NNReal.coe_le_coe,coe_nnnorm,hk]
    exact (hEnv t ht z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  · let c := z*(Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) z
    have hc1 : ‖c‖ ≤ 1 := by
      by_cases h : z ∈ Ioo (-1 : ℝ) 1
      · dsimp [c]
        rw [indicator_of_mem h,Pi.one_apply,mul_one]
        change |z| ≤ 1
        rw [abs_of_neg hz]
        linarith [h.1]
      · simp [c,indicator_of_notMem h]
    have hn0 : 0 ≤ (2*(K:ℝ)+(N:ℝ)) := by positivity
    have hδe : δ^2 ≤ e := by
      unfold e
      refine le_min ?_ ?_
      · nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]
      · have H := pow_le_pow_left₀ hδ.le (lt_of_not_ge hs).le 2
        simpa only [sq_abs] using H
    have hBound : 2*(K:ℝ)+(N:ℝ) ≤ C*e := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos hδ)).1 (le_max_right C₀ ((2*(K:ℝ)+(N:ℝ))/δ^2))
      exact h1.trans (mul_le_mul_of_nonneg_left hδe hc)
    apply lipschitzOnWith_iff_norm_sub_le.2
    intro x hx y hy
    have hxU : x+z ∈ Iic u := mem_Iic.mpr (by linarith [hx.2])
    have hyU : y+z ∈ Iic u := mem_Iic.mpr (by linarith [hy.2])
    have hU0 := lipschitzOnWith_iff_norm_sub_le.1 hUL
      (mem_Iic.mpr hx.2) (mem_Iic.mpr hy.2)
    have hU1 := lipschitzOnWith_iff_norm_sub_le.1 hUL hxU hyU
    have hA0 := lipschitzOnWith_iff_norm_sub_le.1 hAL hx hy
    rw [show (x+z)-(y+z) = x-y by ring] at hU1
    have hId : J U x z-J U y z =
        (U (x+z)-U (y+z))-(U x-U y)-c*(A x-A y) := by
      dsimp [J,c,SpectrallyNegativeLevy.generatorIntegrand]
      rw [(hU x (hl.trans_le hx.1)).deriv,(hU y (hl.trans_le hy.1)).deriv]
      ring
    rw [hk,hId]
    calc
      _ ≤ ‖U (x+z)-U (y+z)‖+‖U x-U y‖+‖c*(A x-A y)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ((2*(K:ℝ)+(N:ℝ)))*‖x-y‖ := by
        rw [norm_mul]
        have h1 := mul_le_mul_of_nonneg_right hc1 (norm_nonneg (A x-A y))
        nlinarith
      _ ≤ C*e*‖x-y‖ := mul_le_mul_of_nonneg_right hBound (norm_nonneg _)
