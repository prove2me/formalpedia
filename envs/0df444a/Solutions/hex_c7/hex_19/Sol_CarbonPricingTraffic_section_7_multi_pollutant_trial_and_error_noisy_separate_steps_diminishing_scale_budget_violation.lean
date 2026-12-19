-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_diminishing_scale_budget_violation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:36:51.889618+00:00
-- url     : https://prove2.me/submissions/f6641ebb-84ea-4d11-a9ef-6ac3dca49ab7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_c9.hex_14.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (c : ℝ) (hc : 0 < c) (hcC : c * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j * (obs k j - B j)))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      xbar ∈ N.feasible ∧
      ∀ j, Real.sqrt (w j) * (Inst.totalExt (Inst.constExt g) j xbar - B j) ≤
        2 * (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) / (c * Real.sqrt n) := by
  intro n hn A xbar
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun k : ℕ => c / Real.sqrt ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hαk : ∀ k, α k = c / Real.sqrt ((k : ℝ) + 1) := fun k => by rw [hαdef]
  have hsq1 : ∀ k : ℕ, 1 ≤ Real.sqrt ((k : ℝ) + 1) := fun k => by
    rw [Real.one_le_sqrt]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hα : ∀ k, 0 < α k := fun k => by
    rw [hαk]; exact div_pos hc (lt_of_lt_of_le one_pos (hsq1 k))
  have hC0 : 0 ≤ ∑ j, w j * ∑ ip, g j ip ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hαle : ∀ k, α k ≤ c := fun k => by
    rw [hαk, div_le_iff₀ (lt_of_lt_of_le one_pos (hsq1 k))]
    nlinarith [hsq1 k]
  have hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ 2 * μ := fun k =>
    (mul_le_mul_of_nonneg_right (hαle k) hC0).trans hcC
  have hstep' : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * w j * (obs k j - B j)) := by
    intro k j; rw [hαk]; exact hstep k j
  have hS' : ∀ n, ∑ k ∈ Finset.range n, α k *
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S := by
    intro n; simp only [hαk]; exact hS n
  have hAeq : A = ∑ k ∈ Finset.range n, α k := by simp only [A, hαk]
  have hxeq : xbar = fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) /
      ∑ k ∈ Finset.range n, α k := by
    funext ip; simp only [xbar, hαk, A]
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep' k j]; exact le_max_left _ _
  -- noise terms
  set ν : ℕ → ℝ := fun k =>
    Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) with hνdef
  have hsw : ∀ j, 0 < Real.sqrt (w j) := fun j => Real.sqrt_pos.2 (hw j)
  have hsw2 : ∀ j, Real.sqrt (w j) * Real.sqrt (w j) = w j := fun j => Real.mul_self_sqrt (hw j).le
  -- |e_j| · √w_j ≤ ν
  have hνj : ∀ k j, Real.sqrt (w j) * |obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))| ≤
      ν k := by
    intro k j
    have h1 : w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2 ≤
        ∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2 :=
      Finset.single_le_sum (f := fun j => w j * (obs k j -
        Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)
        (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (Finset.mem_univ j)
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (hw j).le, Real.sqrt_sq_eq_abs] at h2
    exact h2
  have hS0 : 0 ≤ S := by simpa using hS' 0
  set r := Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) with hrdef
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  -- price distance stays within r + S
  have hdist : ∀ m, Real.sqrt (∑ j, (lam m j - ls j) ^ 2 / w j) ≤ r + S := fun m =>
    ((section_7_multi_pollutant_trial_and_error_noisy_separate_steps_variable_scale N τ μ hμ hsm g B w hw
      α hα hαC xs hxs ls hls xstar hxstar hB hcs lam h0 obs hstep') m).trans (by linarith [hS' m])
  -- coordinate bound: |λ_j - λ*_j| ≤ √w_j ‖λ - λ*‖_w
  have hcoordw : ∀ (l : J → ℝ) j, |l j - ls j| ≤ Real.sqrt (w j) * Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) := by
    intro l j
    have h1 : (l j - ls j) ^ 2 / w j ≤ ∑ j, (l j - ls j) ^ 2 / w j :=
      Finset.single_le_sum (f := fun j => (l j - ls j) ^ 2 / w j)
        (fun j _ => div_nonneg (sq_nonneg _) (hw j).le) (Finset.mem_univ j)
    rw [← Real.sqrt_mul (hw j).le]
    apply Real.abs_le_sqrt
    rw [div_le_iff₀ (hw j)] at h1
    linarith [mul_comm (w j) (∑ j, (l j - ls j) ^ 2 / w j)]
  -- telescoping with true emissions, up to the noise
  have htel : ∀ m j, w j * ∑ k ∈ Finset.range m,
      α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ≤
        lam m j - lam 0 j + Real.sqrt (w j) * ∑ k ∈ Finset.range m, α k * ν k := by
    intro m j
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hstep' m j, mul_add, mul_add]
      have h1 := le_max_right 0 (lam m j + α m * w j * (obs m j - B j))
      have h2 := hνj m j
      have h3 : w j * (α m * (Inst.totalExt (Inst.constExt g) j (xs (lam m)) - B j)) ≤
          α m * w j * (obs m j - B j) + Real.sqrt (w j) * (α m * ν m) := by
        have e1 : w j * (α m * (Inst.totalExt (Inst.constExt g) j (xs (lam m)) - B j)) =
            α m * w j * (obs m j - B j) + α m * (Real.sqrt (w j) * (Real.sqrt (w j) *
              (Inst.totalExt (Inst.constExt g) j (xs (lam m)) - obs m j))) := by
          rw [← mul_assoc (Real.sqrt (w j)), hsw2 j]; ring
        have e2 : Real.sqrt (w j) * (α m * ν m) = α m * (Real.sqrt (w j) * ν m) := by ring
        rw [e1, e2]
        have h4 : Real.sqrt (w j) * (Inst.totalExt (Inst.constExt g) j (xs (lam m)) - obs m j) ≤
            ν m := by
          have := neg_abs_le (obs m j - Inst.totalExt (Inst.constExt g) j (xs (lam m)))
          have h5 := mul_le_mul_of_nonneg_left (show Inst.totalExt (Inst.constExt g) j (xs (lam m)) -
            obs m j ≤ |obs m j - Inst.totalExt (Inst.constExt g) j (xs (lam m))| by linarith)
            (hsw j).le
          linarith
        have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (hsw j).le) (hα m).le
        linarith
      linarith
  have hbound : ∀ j, lam n j - lam 0 j ≤ Real.sqrt (w j) * (r + (r + S)) := by
    intro j
    have h1 := hcoordw (lam n) j
    have h2 := hcoordw (lam 0) j
    have h3 := mul_le_mul_of_nonneg_left (hdist n) (hsw j).le
    have h4 := le_abs_self (lam n j - ls j)
    have h5 := neg_abs_le (lam 0 j - ls j)
    have e : Real.sqrt (w j) * (r + (r + S)) = Real.sqrt (w j) * r + Real.sqrt (w j) * (r + S) := by ring
    linarith
  -- accumulated step
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hAlow : c * Real.sqrt n ≤ A := by
    have hterm : ∀ k ∈ Finset.range n, c / Real.sqrt n ≤ α k := by
      intro k hk
      rw [hαk]
      have hk' : (k : ℝ) + 1 ≤ n := by
        have := Finset.mem_range.1 hk; exact_mod_cast this
      exact div_le_div_of_nonneg_left hc.le (lt_of_lt_of_le one_pos (hsq1 k))
        (Real.sqrt_le_sqrt hk')
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hAeq] at h
    have e : (n : ℝ) * (c / Real.sqrt n) = c * Real.sqrt n := by
      rw [mul_div_assoc', div_eq_iff hsn.ne']
      rw [mul_assoc, Real.mul_self_sqrt hnpos.le]; ring
    linarith
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hAlow
  have hfeas : ∀ k, xs (lam k) ∈ N.feasible := fun k => (hxs _ (hnn k)).1
  rw [hxeq]
  refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun j => ?_⟩
  · rw [← hAeq]
    exact div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hα k).le ((hfeas k).1 ip)) hApos.le
  · rw [← hAeq]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ k ∈ Finset.range n, ∑ p : N.P i, α k * xs (lam k) ⟨i, p⟩ = α k * N.d i := by
      intro k _
      rw [← Finset.mul_sum, (hfeas k).2 i]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← hAeq]
    field_simp
  · rw [← hAeq]
    have hG : Inst.totalExt (Inst.constExt g) j
        (fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A) =
        (∑ k ∈ Finset.range n, α k * Inst.totalExt (Inst.constExt g) j (xs (lam k))) / A := by
      simp only [Inst.totalExt, Inst.constExt]
      simp only [Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ip _ => ?_
      ring
    have hSum : ∑ k ∈ Finset.range n, α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) =
        ∑ k ∈ Finset.range n, α k * Inst.totalExt (Inst.constExt g) j (xs (lam k)) - A * B j := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hAeq]
    have e : A * (Inst.totalExt (Inst.constExt g) j
        (fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A) - B j) =
        ∑ k ∈ Finset.range n, α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) := by
      rw [hG, hSum]
      field_simp
    have hAX : Real.sqrt (w j) * (A * (Inst.totalExt (Inst.constExt g) j
        (fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A) - B j)) ≤ 2 * (r + S) := by
      rw [e]
      have h1 := htel n j
      have h2 := mul_le_mul_of_nonneg_left (hS' n) (hsw j).le
      have h3 := hbound j
      have h4 : Real.sqrt (w j) * (Real.sqrt (w j) * ∑ k ∈ Finset.range n,
          α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)) ≤
          Real.sqrt (w j) * (2 * (r + S)) := by
        rw [← mul_assoc, hsw2 j]
        have e3 : Real.sqrt (w j) * (2 * (r + S)) = Real.sqrt (w j) * (r + (r + S)) +
            Real.sqrt (w j) * S := by ring
        linarith
      exact le_of_mul_le_mul_left h4 (hsw j)
    set X := Real.sqrt (w j) * (Inst.totalExt (Inst.constExt g) j
        (fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A) - B j) with hX
    have hAX' : A * X ≤ 2 * (r + S) := by
      have : A * X = Real.sqrt (w j) * (A * (Inst.totalExt (Inst.constExt g) j
        (fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A) - B j)) := by rw [hX]; ring
      rw [this]; exact hAX
    have hden : 0 < c * Real.sqrt n := by positivity
    rw [le_div_iff₀ hden]
    rcases le_or_gt X 0 with hx | hx
    · have : X * (c * Real.sqrt n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx hden.le
      linarith
    · have : X * (c * Real.sqrt n) ≤ X * A := mul_le_mul_of_nonneg_left hAlow hx.le
      linarith [mul_comm X A]
