-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_price_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:06:47.500036+00:00
-- url     : https://prove2.me/submissions/0d3bef5a-8822-4088-bea0-3af6f0029fbc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_c2.hex_be.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale
import Theorems.hex_06.hex_8b.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_flow_convergence
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (hdiv : ¬ Summable α) :
    ∃ lb : J → ℝ, (∀ j, 0 ≤ lb j) ∧ xstar ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lb j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) := by
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j; cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  have hE := section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_flow_convergence
    N τ μ hμ hsm g B w hw α hα hαC xs hxs ls hls xstar hxstar hB hcs lam h0 hstep hdiv
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hEdef
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  have htail : ∀ K : ℕ, ∀ M : ℝ, ∃ n : ℕ, M < ∑ k ∈ Finset.Ico K (K + n), α k := by
    intro K M
    have hT := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => (hα k).le)).mp hdiv
    obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp
      (hT.eventually (Filter.eventually_gt_atTop (M + ∑ k ∈ Finset.range K, α k)))
    refine ⟨n0, ?_⟩
    have h := hn0 (K + n0) (by omega)
    have hs := Finset.sum_range_add_sum_Ico α (show K ≤ K + n0 by omega)
    linarith
  -- weighted Fejér: weighted distance to any market-equilibrium price is nonincreasing
  have hwF : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xstar ∈ N.WE τ (Inst.constExt g) l →
      (∀ j, l j * (B j - Gt j xstar) = 0) →
      Antitone (fun k => ∑ j, (lam k j - l j) ^ 2 / w j) := by
    intro l hl0 hlWE hlcs
    obtain ⟨hF, -⟩ := section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale N τ
      μ hμ hsm g B w hw α hα hαC xs hxs l hl0 xstar hlWE hB hlcs lam h0 hstep
    apply antitone_nat_of_succ_le
    intro k
    have := hF k
    have : 0 ≤ α k * μ * E k := mul_nonneg (mul_nonneg (hα k).le hμ.le) (hE0 k)
    linarith
  have hcoord : ∀ (l : J → ℝ) k j, (lam k j - l j) ^ 2 ≤ w j * ∑ i, (lam k i - l i) ^ 2 / w i := by
    intro l k j
    have hwj := hw j
    have h1 : (lam k j - l j) ^ 2 / w j ≤ ∑ i, (lam k i - l i) ^ 2 / w i :=
      Finset.single_le_sum (f := fun i => (lam k i - l i) ^ 2 / w i)
        (fun i _ => div_nonneg (sq_nonneg _) (hw i).le) (Finset.mem_univ j)
    have e : (lam k j - l j) ^ 2 = w j * ((lam k j - l j) ^ 2 / w j) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 hwj.le
  -- bounded prices
  set Dw0 := ∑ j, (lam 0 j - ls j) ^ 2 / w j with hDw0
  set Wsum := ∑ j, w j with hWsum
  have hwle : ∀ j, w j ≤ Wsum := fun j =>
    Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (Finset.mem_univ j)
  have hDw00 : 0 ≤ Dw0 := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hball : ∀ k, lam k ∈ Metric.closedBall ls (Real.sqrt (Wsum * Dw0)) := by
    intro k
    rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro j
    rw [Real.dist_eq]
    apply Real.abs_le_sqrt
    have hDk := hwF ls hls hxstar hcs (Nat.zero_le k)
    have h1 := hcoord ls k j
    have hS0 : 0 ≤ ∑ i, (lam k i - ls i) ^ 2 / w i :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le
    calc (lam k j - ls j) ^ 2 ≤ w j * ∑ i, (lam k i - ls i) ^ 2 / w i := h1
      _ ≤ Wsum * Dw0 := mul_le_mul (hwle j) hDk hS0 (Finset.sum_nonneg fun i _ => (hw i).le)
  obtain ⟨lb, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hball
  have hlimj : ∀ j, Filter.Tendsto (fun k => lam (φ k) j) Filter.atTop (nhds (lb j)) :=
    fun j => (continuous_apply j).continuousAt.tendsto.comp hlim
  have hlb0 : ∀ j, 0 ≤ lb j := fun j =>
    ge_of_tendsto (hlimj j) (Filter.Eventually.of_forall fun k => hnn (φ k) j)
  -- emissions converge to those of xstar
  have hGconv : ∀ j, Filter.Tendsto (fun k => Gt j (xs (lam k))) Filter.atTop
      (nhds (Gt j xstar)) := by
    intro j
    set Kj := ∑ ip, g j ip ^ 2
    have hdiff : ∀ k, Gt j (xs (lam k)) - Gt j xstar =
        ∑ ip, g j ip * (xs (lam k) ip - xstar ip) := by
      intro k
      simp only [hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
    have hsq : Filter.Tendsto (fun k => (Gt j (xs (lam k)) - Gt j xstar) ^ 2)
        Filter.atTop (nhds 0) := by
      have hlim' : Filter.Tendsto (fun k => Kj * E k) Filter.atTop (nhds 0) := by
        simpa using hE.const_mul Kj
      refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) hlim'
      rw [hdiff k]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have habs : Filter.Tendsto (fun k => |Gt j (xs (lam k)) - Gt j xstar|)
        Filter.atTop (nhds 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at this
      refine this.congr fun k => ?_
      simp [Function.comp, Real.sqrt_sq_eq_abs]
    have h0' : Filter.Tendsto (fun k => Gt j (xs (lam k)) - Gt j xstar) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le) habs
    simpa using h0'.add_const (Gt j xstar)
  -- the equilibrium at the cluster point is xstar
  have hxlb : xs lb = xstar := by
    set Fd := ∑ ip, (xs lb ip - xstar ip) ^ 2
    have hlip : ∀ k, μ ^ 2 * ∑ ip, (xs lb ip - xs (lam (φ k)) ip) ^ 2 ≤
        ∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2 := fun k =>
      (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g (lam (φ k)) lb (xs (lam (φ k)))
        (xs lb) (hxs _ (hnn (φ k))) (hxs lb hlb0)).2
    have hRcont : Continuous (fun l : J → ℝ => ∑ ip, (∑ j, (lb j - l j) * g j ip) ^ 2) := by
      fun_prop
    have hR : Filter.Tendsto (fun k => ∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2)
        Filter.atTop (nhds 0) := by
      have := (hRcont.tendsto lb).comp hlim
      simpa [Function.comp_def] using this
    have hbound : ∀ k, Fd ≤ 2 * (∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2) / μ ^ 2 +
        2 * E (φ k) := by
      intro k
      have h1 : Fd ≤ 2 * ∑ ip, (xs lb ip - xs (lam (φ k)) ip) ^ 2 + 2 * E (φ k) := by
        simp only [Fd, hEdef, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ip _ => by
          nlinarith [sq_nonneg (xs lb ip - 2 * xs (lam (φ k)) ip + xstar ip)]
      have h2 : ∑ ip, (xs lb ip - xs (lam (φ k)) ip) ^ 2 ≤
          (∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2) / μ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith [hlip k]
      have : 2 * ∑ ip, (xs lb ip - xs (lam (φ k)) ip) ^ 2 ≤
          2 * (∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2) / μ ^ 2 := by
        rw [mul_div_assoc]; linarith
      linarith
    have hlimb : Filter.Tendsto (fun k => 2 * (∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2) /
        μ ^ 2 + 2 * E (φ k)) Filter.atTop (nhds 0) := by
      have h1 := (hR.const_mul 2).div_const (μ ^ 2)
      have h2 := (hE.comp hφ.tendsto_atTop).const_mul 2
      simpa using h1.add h2
    have hFd : Fd ≤ 0 := ge_of_tendsto' hlimb hbound
    have hFd0 : Fd = 0 := le_antisymm hFd (Finset.sum_nonneg fun ip _ => sq_nonneg _)
    funext ip
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun ip _ => sq_nonneg _)).mp hFd0 ip
      (Finset.mem_univ ip)
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  have hxlbWE : xstar ∈ N.WE τ (Inst.constExt g) lb := by rw [← hxlb]; exact hxs lb hlb0
  -- complementary slackness at the cluster point
  have hcslb : ∀ j, lb j * (B j - Gt j xstar) = 0 := by
    intro j
    rcases eq_or_lt_of_le (hB j) with heq | hlt
    · change Gt j xstar = B j at heq
      rw [heq, sub_self, mul_zero]
    change Gt j xstar < B j at hlt
    set c0 := B j - Gt j xstar with hc0def
    have hc0pos : 0 < c0 := by simp only [c0]; linarith
    set c := w j * c0 with hcdef
    have hcpos : 0 < c := mul_pos (hw j) hc0pos
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((hGconv j).eventually (gt_mem_nhds (show Gt j xstar < B j - c0 / 2 by
        simp only [c0]; linarith)))
    have hdec : ∀ k, K ≤ k → lam (k + 1) j ≤ max 0 (lam k j - α k * (c / 2)) := by
      intro k hk
      rw [hstep k j]
      apply max_le_max le_rfl
      have h1 := hK k hk
      have h2 : α k * w j * (Gt j (xs (lam k)) - B j) ≤ α k * w j * (-(c0 / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_pos (hα k) (hw j)).le
      have e : α k * w j * (-(c0 / 2)) = -(α k * (c / 2)) := by simp only [hcdef]; ring
      change lam k j + α k * w j * (Gt j (xs (lam k)) - B j) ≤ lam k j - α k * (c / 2)
      linarith
    have hiter : ∀ i : ℕ, lam (K + i) j ≤
        max 0 (lam K j - (∑ k ∈ Finset.Ico K (K + i), α k) * (c / 2)) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := hdec (K + i) (Nat.le_add_right K i)
        rw [← add_assoc]
        refine h1.trans (max_le (le_max_left _ _) ?_)
        rw [Finset.sum_Ico_succ_top (by omega)]
        rcases le_total 0 (lam K j - (∑ k ∈ Finset.Ico K (K + i), α k) * (c / 2)) with ha | ha
        · rw [max_eq_right ha] at ih
          exact le_max_of_le_right (by nlinarith)
        · rw [max_eq_left ha] at ih
          have : 0 ≤ α (K + i) * (c / 2) := mul_nonneg (hα _).le (by linarith)
          exact le_max_of_le_left (by linarith)
    obtain ⟨n, hn⟩ := htail K (lam K j / (c / 2))
    have hzero : ∀ k, K + n ≤ k → lam k j = 0 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have h := hiter n
        have : lam K j - (∑ k ∈ Finset.Ico K (K + n), α k) * (c / 2) ≤ 0 := by
          rw [div_lt_iff₀ (by linarith)] at hn; linarith
        rw [max_eq_left this] at h
        exact le_antisymm h (hnn _ j)
      | succ k hk ih =>
        have h := hdec k (le_trans (Nat.le_add_right K n) hk)
        have : 0 ≤ α k * (c / 2) := mul_nonneg (hα k).le (by linarith)
        rw [ih, zero_sub, max_eq_left (by linarith)] at h
        exact le_antisymm h (hnn _ j)
    have hev : ∀ᶠ k in Filter.atTop, lam (φ k) j = 0 := by
      rw [Filter.eventually_atTop]
      exact ⟨K + n, fun k hk => hzero (φ k) (le_trans hk (hφ.id_le k))⟩
    have hlb : lb j = 0 :=
      tendsto_nhds_unique (hlimj j) (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))
    rw [hlb, zero_mul]
  -- weighted Fejér with respect to lb: the whole sequence converges
  have hDmono := hwF lb hlb0 hxlbWE hcslb
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - lb j) ^ 2 / w j with hDdef
  have hD0 : ∀ k, 0 ≤ D k := fun k =>
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hDsub : Filter.Tendsto (fun k => D (φ k)) Filter.atTop (nhds 0) := by
    have hcont : Continuous (fun l : J → ℝ => ∑ j, (l j - lb j) ^ 2 / w j) := by fun_prop
    have := (hcont.tendsto lb).comp hlim
    simpa [Function.comp_def] using this
  have hDlim : Filter.Tendsto D Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hDsub) ε hε
    refine ⟨φ N0, fun n hn => ?_⟩
    have h1 := hN0 N0 le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD0 _)] at h1 ⊢
    exact lt_of_le_of_lt (hDmono hn) h1
  have hlamlim : Filter.Tendsto lam Filter.atTop (nhds lb) := by
    rw [tendsto_pi_nhds]
    intro j
    have hsq : ∀ k, |lam k j - lb j| ≤ Real.sqrt (w j * D k) := fun k =>
      Real.abs_le_sqrt (hcoord lb k j)
    have hs : Filter.Tendsto (fun k => Real.sqrt (w j * D k)) Filter.atTop (nhds 0) := by
      have hw0 : Filter.Tendsto (fun k => w j * D k) Filter.atTop (nhds 0) := by
        simpa using hDlim.const_mul (w j)
      have := (Real.continuous_sqrt.tendsto 0).comp hw0
      simpa [Function.comp_def] using this
    have : Filter.Tendsto (fun k => lam k j - lb j) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le.trans (hsq k)) hs
    simpa using this.add_const (lb j)
  exact ⟨lb, hlb0, hxlbWE, hcslb, hlamlim⟩
