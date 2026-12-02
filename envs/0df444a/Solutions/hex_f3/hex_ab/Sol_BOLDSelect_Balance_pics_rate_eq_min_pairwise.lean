-- Prove2me | solution 1 for BOLDSelect.Balance.pics_rate_eq_min_pairwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:22:01.971528+00:00
-- url     : https://prove2.me/submissions/204c508e-fd7c-4c3a-bcd7-7245a6162695

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → ℕ → ℝ)
    (P : ℕ → ℝ) (r : ι → ℝ)
    (hp : ∀ x, ∀ᶠ n in atTop, 0 < p x n)
    (hlow : ∀ x, ∀ᶠ n in atTop, p x n ≤ P n)
    (hup : ∀ᶠ n in atTop, P n ≤ ∑ x, p x n)
    (hr : ∀ x, Tendsto (fun n : ℕ => -Real.log (p x n) / n) atTop (𝓝 (r x))) :
    Tendsto (fun n : ℕ => -Real.log (P n) / n) atTop (𝓝 (⨅ x, r x)) := by
  obtain ⟨x0, hx0⟩ := exists_eq_ciInf_of_finite (f := r)
  have hm : ∀ x, (⨅ x, r x) ≤ r x := fun x => ciInf_le (Finite.bddBelow_range r) x
  set m := ⨅ x, r x with hmdef
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast hn
  rw [tendsto_order]
  constructor
  · intro a ha
    set ε := (m - a) / 3 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hall : ∀ᶠ n in atTop, ∀ x, r x - ε < -Real.log (p x n) / n := by
      rw [eventually_all]
      intro x
      exact (hr x).eventually (lt_mem_nhds (by linarith))
    have hall2 : ∀ᶠ n in atTop, ∀ x, 0 < p x n := eventually_all.2 hp
    have hc : Tendsto (fun n : ℕ => Real.log (Fintype.card ι : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hc2 : ∀ᶠ n : ℕ in atTop, Real.log (Fintype.card ι : ℝ) / n < ε :=
      hc.eventually (gt_mem_nhds hε0)
    filter_upwards [hall, hall2, hc2, hup, hlow x0, hpos] with n h1 h2 h3 h4 h5 h6
    have hP0 : 0 < P n := lt_of_lt_of_le (h2 x0) h5
    -- each term is at most `exp (-(n (m - ε)))`
    have hb : ∀ x, p x n ≤ Real.exp (-(n * (m - ε))) := by
      intro x
      have e1 := h1 x
      have e2 : m - ε < -Real.log (p x n) / n := lt_of_le_of_lt (by linarith [hm x]) e1
      rw [lt_div_iff₀ h6] at e2
      rw [← Real.exp_log (h2 x)]
      exact Real.exp_le_exp.2 (by linarith)
    have hsum : P n ≤ (Fintype.card ι : ℝ) * Real.exp (-(n * (m - ε))) := by
      calc P n ≤ ∑ x, p x n := h4
        _ ≤ ∑ _x : ι, Real.exp (-(n * (m - ε))) := Finset.sum_le_sum fun x _ => hb x
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hlog : Real.log (P n) ≤ Real.log (Fintype.card ι : ℝ) - n * (m - ε) := by
      have := Real.log_le_log hP0 hsum
      rwa [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
    rw [lt_div_iff₀ h6]
    rw [div_lt_iff₀ h6] at h3
    nlinarith
  · intro a ha
    have e := (hr x0).eventually (gt_mem_nhds (show r x0 < a by rw [hx0]; exact ha))
    filter_upwards [e, hp x0, hlow x0, hpos] with n h1 h2 h3 h4
    refine lt_of_le_of_lt ?_ h1
    apply div_le_div_of_nonneg_right _ h4.le
    exact neg_le_neg (Real.log_le_log h2 h3)


