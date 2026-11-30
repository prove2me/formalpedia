-- Prove2me | solution 1 for HouseAllocLT.LowerBound.budget_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:51:05.254137+00:00
-- url     : https://prove2.me/submissions/3bcae0a6-bb59-4e9d-ab05-89825658e5e3

import Definitions.hex_f7.hex_4c.Def_HouseAllocLT_LowerBound_B

open scoped BigOperators Topology
open Filter Classical

namespace HouseAllocLT.LowerBound.AuxBL
open HouseAllocLT.LowerBound

lemma harm_step (k : ℕ) : ((harmonic (k+1) : ℚ) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
  rw [harmonic_succ]; push_cast; ring

lemma log_succ_le (x : ℝ) (hx : 0 < x) : Real.log (x + 1) - Real.log x ≤ 1 / x := by
  rw [← Real.log_div (by linarith) hx.ne']
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
  have h2 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
  linarith

lemma le_log_succ (x : ℝ) (hx : 0 < x) : 1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / (x + 1) by positivity)
  rw [Real.log_div hx.ne' (by linarith)] at h
  have h2 : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith

lemma harm_diff_lower (m d : ℕ) :
    Real.log (((m + d : ℕ) : ℝ) + 1) - Real.log ((m : ℝ) + 1) ≤
      (harmonic (m + d) : ℝ) - (harmonic m : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, harm_step]
    have h := log_succ_le (((m + d : ℕ) : ℝ) + 1) (by positivity)
    push_cast at h ih ⊢
    linarith

lemma harm_diff_upper (m d : ℕ) (hm : 1 ≤ m) :
    (harmonic (m + d) : ℝ) - (harmonic m : ℝ) ≤
      Real.log ((m + d : ℕ) : ℝ) - Real.log (m : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, harm_step]
    have hpos : (0 : ℝ) < ((m + d : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((m + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + d)
      linarith
    have h := le_log_succ (((m + d : ℕ) : ℝ)) hpos
    push_cast at h ih ⊢
    linarith

lemma t_mem {n : ℕ} (hn : 1 ≤ n) :
    t n < n ∧ (harmonic n : ℝ) - (harmonic (n - t n) : ℝ) ≤ 1 := by
  have hne : ((Finset.range n).filter
      (fun k => (harmonic n : ℝ) - (harmonic (n - k) : ℝ) ≤ 1)).Nonempty :=
    ⟨0, by simp; omega⟩
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup _ hne id
  have ht : t n = k := by unfold t; rw [hkeq]; rfl
  rw [ht]
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  exact hk

lemma t_max {n k : ℕ} (hk : k < n) (hle : (harmonic n : ℝ) - (harmonic (n - k) : ℝ) ≤ 1) :
    k ≤ t n := by
  unfold t
  exact Finset.le_sup (f := id) (by simp [hk]; linarith)

/-- Key facts for n ≥ 2, with M = n - t n. -/
lemma key {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n - t n ∧ J n ≤ 1 ∧ 1 < J n + 1 / ((n - t n : ℕ) : ℝ) := by
  obtain ⟨htn, hJ⟩ := t_mem (n := n) (by omega)
  refine ⟨by omega, hJ, ?_⟩
  have hgt : 1 < (harmonic n : ℝ) - (harmonic (n - t n - 1) : ℝ) := by
    by_cases hc : t n + 1 < n
    · by_contra hcon
      push Not at hcon
      have := t_max (n := n) (k := t n + 1) hc (by
        have e : n - (t n + 1) = n - t n - 1 := by omega
        rw [e]; exact hcon)
      omega
    · have e : n - t n - 1 = 0 := by omega
      rw [e]
      have h := harm_diff_lower 1 (n - 1)
      have e2 : 1 + (n - 1) = n := by omega
      rw [e2] at h
      have hlog : Real.log 2 < Real.log ((n : ℝ) + 1) := by
        apply Real.log_lt_log (by norm_num)
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      simp only [harmonic_zero, Rat.cast_zero, sub_zero]
      have h1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic]
      rw [h1] at h
      norm_num at h
      linarith
  have hs := harm_step (n - t n - 1)
  have e : n - t n - 1 + 1 = n - t n := by omega
  rw [e] at hs
  have e2 : ((n - t n - 1 : ℕ) : ℝ) + 1 = ((n - t n : ℕ) : ℝ) := by
    rw [← e]; push_cast; ring
  rw [e2] at hs
  unfold J
  linarith

end HouseAllocLT.LowerBound.AuxBL

open HouseAllocLT.LowerBound HouseAllocLT.LowerBound.AuxBL in
theorem solution :
    Tendsto (fun n : ℕ => B n / (n : ℝ)) atTop (𝓝 (1 - Real.exp (-1))) := by
  set E := Real.exp (-1) with hEdef
  have hE : E * Real.exp 1 = 1 := by rw [hEdef, ← Real.exp_add]; simp
  have hEpos : 0 < E := Real.exp_pos _
  set M : ℕ → ℝ := fun n => ((n - t n : ℕ) : ℝ) with hMdef
  -- lower bound: (n+1) E ≤ M + 1
  have hlow : ∀ n : ℕ, 2 ≤ n → ((n : ℝ) + 1) * E ≤ M n + 1 := by
    intro n hn
    obtain ⟨h1, hJ, -⟩ := key hn
    have hl := harm_diff_lower (n - t n) (t n)
    have e : n - t n + t n = n := by omega
    rw [e] at hl
    have hJ' : (harmonic n : ℝ) - (harmonic (n - t n) : ℝ) ≤ 1 := hJ
    have hM1 : (0 : ℝ) < M n + 1 := by positivity
    have hlog : Real.log (((n : ℝ) + 1) / (M n + 1)) ≤ 1 := by
      rw [Real.log_div (by positivity) hM1.ne']
      simp only [hMdef]; linarith
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hM1] at hlog
    calc ((n : ℝ) + 1) * E ≤ Real.exp 1 * (M n + 1) * E :=
          mul_le_mul_of_nonneg_right hlog hEpos.le
      _ = M n + 1 := by rw [mul_comm (Real.exp 1), mul_assoc, mul_comm (Real.exp 1), hE, mul_one]
  -- upper bound: M/n < exp(1/M - 1)
  have hup : ∀ n : ℕ, 2 ≤ n → M n / n < Real.exp (1 / M n - 1) := by
    intro n hn
    obtain ⟨h1, -, hJ⟩ := key hn
    have hu := harm_diff_upper (n - t n) (t n) h1
    have e : n - t n + t n = n := by omega
    rw [e] at hu
    have hMpos : (0 : ℝ) < M n := by simp only [hMdef]; exact_mod_cast h1
    have hnpos : (0 : ℝ) < n := by positivity
    rw [← Real.log_lt_iff_lt_exp (by positivity), Real.log_div hMpos.ne' hnpos.ne']
    unfold J at hJ
    simp only [hMdef] at hMpos ⊢
    linarith
  have hMtop : Tendsto M atTop atTop := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * E - 1) atTop atTop := by
      apply tendsto_atTop_add_const_right
      apply Tendsto.atTop_mul_const hEpos
      exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ h
    filter_upwards [eventually_ge_atTop 2] with n hn
    linarith [hlow n hn]
  have hinv : Tendsto (fun n => 1 / M n) atTop (𝓝 0) := by
    have := hMtop.inv_tendsto_atTop
    simp only [one_div]
    exact this
  have hupper : Tendsto (fun n => Real.exp (1 / M n - 1)) atTop (𝓝 E) := by
    have := (Real.continuous_exp.tendsto _).comp (hinv.sub_const 1)
    rw [zero_sub] at this
    exact this
  have hinvn : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlower : Tendsto (fun n : ℕ => E + (E - 1) * (1 / (n : ℝ))) atTop (𝓝 E) := by
    simpa using (tendsto_const_nhds (x := E)).add ((tendsto_const_nhds (x := E - 1)).mul hinvn)
  have hMn : Tendsto (fun n : ℕ => M n / n) atTop (𝓝 E) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hnpos : (0 : ℝ) < n := by positivity
      have := hlow n hn
      rw [le_div_iff₀ hnpos]
      have : (E + (E - 1) * (1 / (n : ℝ))) * n = (n + 1) * E - 1 := by field_simp; ring
      linarith
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact (hup n hn).le
  -- remainder R/n → 0
  set R : ℕ → ℝ := fun n => M n * (1 - J n) with hRdef
  have hR : ∀ n : ℕ, 2 ≤ n → 0 ≤ R n ∧ R n ≤ 1 := by
    intro n hn
    obtain ⟨h1, hJ, hgt⟩ := key hn
    have hMpos : (0 : ℝ) < M n := by simp only [hMdef]; exact_mod_cast h1
    refine ⟨mul_nonneg hMpos.le (by linarith), ?_⟩
    have : 1 - J n < 1 / M n := by simp only [hMdef]; linarith
    have := mul_lt_mul_of_pos_left this hMpos
    rw [mul_one_div_cancel hMpos.ne'] at this
    exact this.le
  have hRn : Tendsto (fun n : ℕ => R n / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinvn ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact div_nonneg (hR n hn).1 (by positivity)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact div_le_div_of_nonneg_right (hR n hn).2 (by positivity)
  have hfin : Tendsto (fun n : ℕ => 1 - M n / n + R n / n) atTop (𝓝 (1 - E + 0)) :=
    (tendsto_const_nhds.sub hMn).add hRn
  rw [add_zero] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnpos : (0 : ℝ) < n := by positivity
  obtain ⟨htn, -⟩ := t_mem (n := n) (by omega)
  have hB : B n = (t n : ℝ) + M n * (1 - J n) := by
    unfold B; rw [if_pos hn]
  have hcast : (t n : ℝ) = n - M n := by
    simp only [hMdef]; rw [Nat.cast_sub htn.le]; ring
  rw [hB, hcast]
  simp only [hRdef]
  field_simp
