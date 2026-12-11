-- Prove2me | solution 1 for HilbertPolya.zeros_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:47:49.609521+00:00
-- url     : https://prove2.me/submissions/bfb88cda-9a3f-4e26-bef5-5d0e1db1c1e0

import Mathlib
import Definitions.hex_6e.hex_00.Def_RiemannVonMangoldt_ZeroCounts
import Theorems.hex_a3.hex_65.Thm_RiemannVonMangoldt_riemann_von_mangoldt

open Filter Asymptotics

theorem solution :
    ∀ M : ℝ, ∃ s : ℂ, riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ M < s.im := by
  by_contra hcon
  have hcon' : ∃ M : ℝ, ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.im ≤ M := by
    by_contra h
    apply hcon
    intro M
    by_contra h2
    apply h
    refine ⟨M, fun s hz h0 h1 => ?_⟩
    by_contra h3
    exact h2 ⟨s, hz, h0, h1, not_le.mp h3⟩
  obtain ⟨M, hM⟩ := hcon'
  have hconst : ∀ T : ℝ, M ≤ T →
      RiemannVonMangoldt.zetaZeroCount T = RiemannVonMangoldt.zetaZeroCount M := by
    intro T hT
    unfold RiemannVonMangoldt.zetaZeroCount
    have hset : {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0} =
        {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ M ∧ riemannZeta s = 0} := by
      ext s
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h1, h2, _, h4⟩
        exact ⟨h0, h1, h2, hM s h4 h0 h1, h4⟩
      · rintro ⟨h0, h1, h2, h3, h4⟩
        exact ⟨h0, h1, h2, h3.trans hT, h4⟩
    rw [hset]
  have hO := RiemannVonMangoldt.riemann_von_mangoldt
  have hO' : (fun T : ℝ => RiemannVonMangoldt.zetaZeroCount M -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi)))
      =O[atTop] Real.log := by
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop M] with T hT
    rw [hconst T hT]
  have hc : (fun _ : ℝ => RiemannVonMangoldt.zetaZeroCount M) =O[atTop] Real.log := by
    apply IsLittleO.isBigO
    rw [isLittleO_const_left]
    right
    exact tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop
  have hf : (fun T : ℝ => T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi))
      =O[atTop] Real.log := by
    have h := hc.sub hO'
    refine h.congr' ?_ EventuallyEq.rfl
    filter_upwards with T
    ring
  have hlit : (fun T : ℝ => T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi))
      =o[atTop] (fun T : ℝ => T) := hf.trans_isLittleO Real.isLittleO_log_id_atTop
  have hev := hlit.def (show (0 : ℝ) < 1 / 2 by norm_num)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hev2 : ∀ᶠ T : ℝ in atTop, T ≤
      T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) := by
    filter_upwards [eventually_ge_atTop (2 * Real.pi * Real.exp (1 + 2 * Real.pi)),
      eventually_gt_atTop (0 : ℝ)] with T hT hT0
    have h1 : Real.exp (1 + 2 * Real.pi) ≤ T / (2 * Real.pi) := by
      rw [le_div_iff₀ hpi]
      linarith
    have h2 : 1 + 2 * Real.pi ≤ Real.log (T / (2 * Real.pi)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact h1
    have h3 : (0 : ℝ) ≤ T / (2 * Real.pi) := by positivity
    have h4 : T / (2 * Real.pi) * (2 * Real.pi) = T := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  obtain ⟨T, hT1, hT2, hT3⟩ := (hev.and (hev2.and (eventually_gt_atTop (0 : ℝ)))).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT3] at hT1
  have := le_abs_self (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi))
  linarith
