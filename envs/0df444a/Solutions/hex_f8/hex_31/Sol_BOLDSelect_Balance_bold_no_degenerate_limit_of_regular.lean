-- Prove2me | solution 1 for BOLDSelect.Balance.bold_no_degenerate_limit_of_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:26:52.153576+00:00
-- url     : https://prove2.me/submissions/25c9908e-2f6c-4fb3-b722-ee5dba5afb78

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Theorems.hex_8a.hex_f8.Thm_BOLDSelect_Balance_balance_terms_frozen
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
import Theorems.hex_10.hex_ad.Thm_BOLDSelect_Balance_sampleMean_mem
import Theorems.hex_f0.hex_c6.Thm_BOLDSelect_Balance_sampleMean_tendsto

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance


private lemma convex_tangent {f : ℝ → ℝ} {S : Set ℝ} (hc : ConvexOn ℝ S f) {w v d : ℝ} (hw : w ∈ S)
    (hv : v ∈ S) (hd : HasDerivAt f d w) : f w + d * (v - w) ≤ f v := by
  rcases lt_trichotomy w v with h | h | h
  · have := hc.le_slope_of_hasDerivAt hw hv h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
    linarith
  · subst h; simp
  · have := hc.slope_le_of_hasDerivAt hv hw h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
    linarith

/-- tangent inequality for a rate function on a segment of its effective domain -/
private lemma rate_tangent {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (q c d : ℝ)
    (hdom : ∀ v ∈ uIcc c d, (v, q) ∈ effDom Fam x) {w v : ℝ} (hw : w ∈ uIcc c d)
    (hv : v ∈ uIcc c d) :
    (rateI Fam x w q).toReal + rateD Fam x w q * (v - w) ≤ (rateI Fam x v q).toReal := by
  have hc := rateI_toReal_convexOn Fam x q (hFam x q) (uIcc c d) (convex_uIcc c d)
    (fun v hv => interior_subset (hdom v hv))
  exact convex_tangent hc hw hv
    (rateI_differentiableAt_of_mem_effDom Fam x w q (hFam x q) (hdom w hw)).hasDerivAt

/-- The degenerate-limit estimate under local non-degeneracy of `D` at `p`: if one alternative
`y` is sampled `N_n → ∞` times with means `θ_n → p`, another `x` is frozen with `K` samples and
mean exactly `p`, and `u_n` solves (10) between them, then the rate of `y` at `u_n` is negligible
compared with the rate of `x` at `u_n` (which is positive whenever `θ_n ≠ p`). -/
private lemma degenerate_root_rates {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (x y : Fin M)
    (p : ℝ) (hpx : p ∈ Θ x) (κ L ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hRx : ∀ θ v : ℝ, |θ - p| < ρ → |v - p| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (hRy : ∀ θ v : ℝ, |θ - p| < ρ → |v - p| < ρ →
      κ * |v - θ| ≤ |rateD Fam y v θ| ∧ |rateD Fam y v θ| ≤ L * |v - θ|)
    (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Θ y) (hθl : Tendsto θ atTop (𝓝 p))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (K : ℕ) (u : ℕ → ℝ)
    (hu : ∀ᶠ n in atTop, u n ∈ uIcc (θ n) p ∧
      (N n : ℝ) * rateD Fam y (u n) (θ n) + (K : ℝ) * rateD Fam x (u n) p = 0) :
    ∀ η > 0, ∀ᶠ n in atTop,
      (rateI Fam y (u n) (θ n)).toReal ≤ η * (rateI Fam x (u n) p).toReal ∧
        (θ n ≠ p → 0 < (rateI Fam x (u n) p).toReal) := by
  intro η hη
  have hL : 0 ≤ L := by
    have hpr : |p + ρ / 2 - p| = ρ / 2 := by
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    have h := hRx p (p + ρ / 2) (by simp [hρ]) (by rw [hpr]; linarith)
    rw [hpr] at h
    have : κ * (ρ / 2) ≤ L * (ρ / 2) := h.1.trans h.2
    have : κ ≤ L := le_of_mul_le_mul_right this (by positivity)
    linarith
  -- choose `N` large
  set A := (K : ℝ) * L / κ
  have hA : 0 ≤ A := by positivity
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, 0 < N0 ∧ L * A ^ 2 ≤ η * κ / 4 * N0 ^ 2 := by
    refine ⟨(L * A ^ 2 + 1) / (η * κ / 4) + 1, by positivity, ?_⟩
    set Q := η * κ / 4 with hQ
    have hQ0 : 0 < Q := by positivity
    have h1 : L * A ^ 2 + 1 ≤ Q * ((L * A ^ 2 + 1) / Q + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hQ0.ne']; linarith
    have h2 : (L * A ^ 2 + 1) / Q + 1 ≤ ((L * A ^ 2 + 1) / Q + 1) ^ 2 := by
      have : 1 ≤ (L * A ^ 2 + 1) / Q + 1 := by
        have : 0 ≤ (L * A ^ 2 + 1) / Q := by positivity
        linarith
      nlinarith
    nlinarith
  obtain ⟨hN0pos, hN0⟩ := hN0
  have hNbig : ∀ᶠ n in atTop, N0 ≤ (N n : ℝ) := by
    obtain ⟨k, hk⟩ := exists_nat_ge N0
    filter_upwards [hN.eventually_ge_atTop k] with n hn
    exact hk.trans (by exact_mod_cast hn)
  have hnear : ∀ᶠ n in atTop, |θ n - p| < ρ := by
    have := (Metric.tendsto_nhds.1 hθl) ρ hρ
    filter_upwards [this] with n hn; rwa [Real.dist_eq] at hn
  filter_upwards [hu, hNbig, hnear] with n ⟨hun, heq⟩ hNn hθn
  set t := θ n
  set v := u n
  have hNpos : (0 : ℝ) < N n := lt_of_lt_of_le hN0pos hNn
  -- the segment and its geometry
  have hdomy : ∀ w ∈ uIcc t p, (w, t) ∈ effDom Fam y := fun w hw =>
    hΘ.2.2 y x t (hθ n) p hpx w hw
  have hdomx : ∀ w ∈ uIcc t p, (w, p) ∈ effDom Fam x := fun w hw =>
    hΘ.2.2 x y p hpx t (hθ n) w (by rwa [uIcc_comm])
  obtain ⟨hiy, hmy⟩ := hΘ.2.1 y t (hθ n)
  obtain ⟨hix, hmx⟩ := hΘ.2.1 x p hpx
  have hIy0 : (rateI Fam y t t).toReal = 0 := by
    rw [rateI_self_eq_zero Fam y t (hFam _ _) hiy hmy, EReal.toReal_zero]
  have hIx0 : (rateI Fam x p p).toReal = 0 := by
    rw [rateI_self_eq_zero Fam x p (hFam _ _) hix hmx, EReal.toReal_zero]
  have hIxnn : ∀ w, 0 ≤ (rateI Fam x w p).toReal := fun w =>
    EReal.toReal_nonneg (rateI_nonneg Fam x w p (hFam _ _))
  have hvnear : |v - p| < ρ := by
    rcases mem_uIcc.1 hun with h | h
    · rw [abs_lt] at hθn ⊢; constructor <;> linarith [h.1, h.2]
    · rw [abs_lt] at hθn ⊢; constructor <;> linarith [h.1, h.2]
  -- `|v - t| + |v - p| = |t - p|`
  have hsplit : |v - t| + |v - p| = |t - p| := by
    rcases mem_uIcc.1 hun with h | h
    · rw [abs_of_nonneg (by linarith [h.1]), abs_of_nonpos (by linarith [h.2]),
        abs_of_nonpos (by linarith [h.1, h.2])]; ring
    · rw [abs_of_nonpos (by linarith [h.2]), abs_of_nonneg (by linarith [h.1]),
        abs_of_nonneg (by linarith [h.1, h.2])]; ring
  have hpp : p ∈ uIcc t p := right_mem_uIcc
  have htt : t ∈ uIcc t p := left_mem_uIcc
  -- (c) upper bound for the rate of `y`
  have hIy : (rateI Fam y v t).toReal ≤ |rateD Fam y v t| * |v - t| := by
    have := rate_tangent Fam hFam y t t p hdomy hun htt
    rw [hIy0] at this
    have h2 : -(rateD Fam y v t * (t - v)) ≤ |rateD Fam y v t| * |v - t| := by
      rw [← abs_mul]
      calc -(rateD Fam y v t * (t - v)) = rateD Fam y v t * (v - t) := by ring
        _ ≤ |rateD Fam y v t * (v - t)| := le_abs_self _
    linarith
  -- (b) the root equation and regularity
  have hRyv := hRy t v hθn hvnear
  have hRxv := hRx p v (by simp [hρ]) hvnear
  have hroot : (N n : ℝ) * |rateD Fam y v t| = (K : ℝ) * |rateD Fam x v p| := by
    have e : (N n : ℝ) * rateD Fam y v t = -((K : ℝ) * rateD Fam x v p) := by linarith
    have := congrArg abs e
    rwa [abs_mul, abs_neg, abs_mul, Nat.abs_cast, Nat.abs_cast] at this
  have hh : (N n : ℝ) * κ * |v - t| ≤ (K : ℝ) * L * |v - p| := by
    have h1 : (N n : ℝ) * (κ * |v - t|) ≤ (N n : ℝ) * |rateD Fam y v t| :=
      mul_le_mul_of_nonneg_left hRyv.1 hNpos.le
    have h2 : (K : ℝ) * |rateD Fam x v p| ≤ (K : ℝ) * (L * |v - p|) :=
      mul_le_mul_of_nonneg_left hRxv.2 (Nat.cast_nonneg _)
    nlinarith
  -- (d) lower bound for the rate of `x` via the midpoint
  set m := (v + p) / 2
  have hm : m ∈ uIcc t p := by
    rcases mem_uIcc.1 hun with h | h
    · exact mem_uIcc.2 (Or.inl ⟨by simp only [m]; linarith [h.1, h.2], by simp only [m]; linarith [h.2]⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by simp only [m]; linarith [h.2], by simp only [m]; linarith [h.1, h.2]⟩)
  have hmnear : |m - p| < ρ := by
    have : m - p = (v - p) / 2 := by simp only [m]; ring
    rw [this, abs_div, abs_two]; linarith [abs_nonneg (v - p)]
  have hIx : κ * |v - p| ^ 2 / 4 ≤ (rateI Fam x v p).toReal := by
    have t1 := rate_tangent Fam hFam x p t p hdomx hm hun
    have t2 := rate_tangent Fam hFam x p t p hdomx hm hpp
    rw [hIx0] at t2
    have hvm : v - m = m - p := by simp only [m]; ring
    rw [hvm] at t1
    have hIm := hIxnn m
    have hpos : 0 ≤ rateD Fam x m p * (m - p) := by linarith
    have habs : rateD Fam x m p * (m - p) = |rateD Fam x m p| * |m - p| := by
      rw [← abs_mul, abs_of_nonneg hpos]
    have hRm := (hRx p m (by simp [hρ]) hmnear).1
    have hmp : |m - p| = |v - p| / 2 := by
      have : m - p = (v - p) / 2 := by simp only [m]; ring
      rw [this, abs_div, abs_two]
    have h3 : κ * |m - p| * |m - p| ≤ |rateD Fam x m p| * |m - p| :=
      mul_le_mul_of_nonneg_right hRm (abs_nonneg _)
    have h4 : κ * |v - p| ^ 2 / 4 = κ * |m - p| * |m - p| := by rw [hmp]; ring
    linarith
  refine ⟨?_, fun hne => ?_⟩
  · -- combine
    by_cases he : v = p
    · -- then `θ n = p` forces both sides zero, otherwise contradiction
      have hvp0 : |v - p| = 0 := by rw [he, sub_self, abs_zero]
      have hvt : |v - t| ≤ 0 := by
        have h1 := hh
        rw [hvp0, mul_zero] at h1
        by_contra hc; push Not at hc
        have : 0 < (N n : ℝ) * κ * |v - t| := mul_pos (mul_pos hNpos hκ) hc
        linarith
      have h2 : |rateD Fam y v t| * |v - t| ≤ |rateD Fam y v t| * 0 :=
        mul_le_mul_of_nonneg_left hvt (abs_nonneg _)
      have h3 : 0 ≤ η * (rateI Fam x v p).toReal := mul_nonneg hη.le (hIxnn v)
      linarith
    · have he' : 0 < |v - p| := abs_pos.2 (sub_ne_zero.2 he)
      have hvt : |v - t| ≤ A / N n * |v - p| := by
        rw [show A / N n * |v - p| = (K * L * |v - p|) / (N n * κ) by
          simp only [A]; field_simp]
        rw [le_div_iff₀ (by positivity)]
        have : |v - t| * (N n * κ) = N n * κ * |v - t| := by ring
        linarith
      have hDy : |rateD Fam y v t| ≤ L * |v - t| := hRyv.2
      have hIy2 : (rateI Fam y v t).toReal ≤ L * |v - t| ^ 2 := by
        have := mul_le_mul_of_nonneg_right hDy (abs_nonneg (v - t))
        nlinarith
      have hsq : |v - t| ^ 2 ≤ (A / N n) ^ 2 * |v - p| ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hvt 2
      have hratio : L * (A / N n) ^ 2 ≤ η * κ / 4 := by
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have : η * κ / 4 * N0 ^ 2 ≤ η * κ / 4 * (N n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN0pos.le hNn 2) (by positivity)
        linarith
      calc (rateI Fam y v t).toReal ≤ L * |v - t| ^ 2 := hIy2
        _ ≤ L * ((A / N n) ^ 2 * |v - p| ^ 2) := mul_le_mul_of_nonneg_left hsq hL
        _ = L * (A / N n) ^ 2 * |v - p| ^ 2 := by ring
        _ ≤ η * κ / 4 * |v - p| ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
        _ = η * (κ * |v - p| ^ 2 / 4) := by ring
        _ ≤ η * (rateI Fam x v p).toReal := mul_le_mul_of_nonneg_left hIx hη.le
  · -- positivity when `θ n ≠ p`
    have hvp : v ≠ p := by
      intro he
      have := hh; rw [he, sub_self, abs_zero, mul_zero] at this
      have h1 : 0 < |p - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
      have : 0 < (N n : ℝ) * κ * |p - t| := by positivity
      linarith
    have : 0 < κ * |v - p| ^ 2 / 4 := by
      have := abs_pos.2 (sub_ne_zero.2 hvp); positivity
    linarith



private lemma rateE_eq_ofReal' {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (x : Fin M) (v s : ℝ)
    (h : (v, s) ∈ effDom Fam x) :
    rateE Fam x v s = ENNReal.ofReal (rateI Fam x v s).toReal := by
  have htop : rateI Fam x v s ≠ ⊤ := interior_subset h
  have hnn := rateI_nonneg Fam x v s (hFam _ _)
  have hbot : rateI Fam x v s ≠ ⊥ := by
    intro hb; rw [hb] at hnn; exact absurd hnn (by simp)
  obtain ⟨r, hr, hEq⟩ : ∃ r : ℝ, 0 ≤ r ∧ rateI Fam x v s = r :=
    ⟨_, EReal.toReal_nonneg hnn, (EReal.coe_toReal htop hbot).symm⟩
  unfold rateE
  rw [hEq, EReal.toReal_coe,
    show ((r : ℝ) : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr], EReal.toENNReal_coe]

private lemma ofReal_ratio_le (a c η : ℝ) (hη : 0 < η) (hc : 0 ≤ c) (h : a ≤ η * c) :
    ENNReal.ofReal a / ENNReal.ofReal c ≤ ENNReal.ofReal η := by
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_mul hη.le]
  exact ENNReal.ofReal_le_ofReal h

private lemma one_lt_ofReal_ratio (a c : ℝ) (hc : 0 < c) (h : a ≤ 1 / 2 * c) :
    1 < ENNReal.ofReal c / ENNReal.ofReal a := by
  by_cases ha : a ≤ 0
  · rw [ENNReal.ofReal_of_nonpos ha, ENNReal.div_zero (by simpa using hc)]
    exact ENNReal.one_lt_top
  push Not at ha
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using ha)) (Or.inl ENNReal.ofReal_ne_top),
    one_mul, ENNReal.ofReal_lt_ofReal_iff hc]
  linarith

theorem solution
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs) :
    ¬ ∃ s : Fin M, Tendsto (fun n => sampleCount xs n s) atTop atTop ∧
        (∀ x, x ≠ s → ∃ K : ℕ, ∀ᶠ n in atTop, sampleCount xs n x = K) ∧
        ∃ z, z ≠ s ∧ ∀ᶠ n in atTop, sampleMean θ0 w xs n z = μ s := by
  rintro ⟨s, hs, hfrz, -⟩
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hNdef
  set θ : ℕ → Fin M → ℝ := fun n => sampleMean θ0 w xs n with hθdef
  have hθΘ : ∀ n x, θ n x ∈ Θ x := fun n x =>
    sampleMean_mem θ0 w xs x (Θ x) (hΘ.1 x).2.1 (hθ0 x) (hwΘ x) n
  have hlims : Tendsto (fun n => θ n s) atTop (𝓝 (μ s)) :=
    sampleMean_tendsto θ0 w xs s (μ s) (hLLN s) hs
  have hμs : μ s ∈ Ioo (a s) (b s) := (hH s).2
  have hμsΘ : μ s ∈ Θ s := (hΘ.1 s).2.2.1 (Ioo_subset_Icc_self hμs)
  have hfrz' : ∀ x, ∃ K : ℕ, x ≠ s → ∀ᶠ n in atTop, N n x = K := by
    intro x
    by_cases hx : x = s
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨K, hK⟩ := hfrz x hx; exact ⟨K, fun _ => hK⟩
  choose K hK using hfrz'
  -- frozen means
  set pv : Fin M → ℝ := fun x => if K x = 0 then θ0 x else
    (∑ k ∈ Finset.range (K x), w x k) / (K x : ℝ) with hpvdef
  have hθfr : ∀ x, x ≠ s → ∀ᶠ n in atTop, θ n x = pv x := by
    intro x hx
    filter_upwards [hK x hx] with n hn
    simp only [θ, pv, sampleMean]
    simp only [N] at hn
    rw [hn]
  have hpΘ : ∀ x, x ≠ s → pv x ∈ Θ x := by
    intro x hx
    obtain ⟨n, hn⟩ := (hθfr x hx).exists
    rw [← hn]; exact hθΘ n x
  -- eventually only `s` is sampled
  have hsucc : ∀ n x, sampleCount xs (n + 1) x =
      sampleCount xs n x + if xs n = x then 1 else 0 := by
    intro n x
    unfold sampleCount
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  have honly : ∀ᶠ n in atTop, xs n = s := by
    have : ∀ᶠ n in atTop, ∀ x, x ≠ s → N n x = K x ∧ N (n + 1) x = K x := by
      rw [eventually_all]; intro x
      by_cases hx : x = s
      · exact Eventually.of_forall fun _ h => absurd hx h
      · have h1 := hK x hx
        have h2 : ∀ᶠ n in atTop, N (n + 1) x = K x := (tendsto_add_atTop_nat 1).eventually h1
        filter_upwards [h1, h2] with n e1 e2 _ using ⟨e1, e2⟩
    filter_upwards [this] with n hn
    by_contra hne
    obtain ⟨e1, e2⟩ := hn (xs n) hne
    have := hsucc n (xs n)
    simp only [N] at e1 e2
    rw [if_pos rfl, e1, e2] at this
    omega
  -- the two estimates for every frozen alternative
  set c := 1 / (2 * (M : ℝ)) with hcdef
  have hM0' : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hc : 0 < c := by positivity
  have hterms : ∀ x, x ≠ s →
      (∀ᶠ n in atTop, rateE Fam s (root Fam (N n) (θ n) s x) (θ n s) /
          rateE Fam x (root Fam (N n) (θ n) s x) (θ n x) ≤ ENNReal.ofReal c) ∧
      (∀ᶠ n in atTop, θ n s ≠ θ n x → 1 < rateE Fam x (root Fam (N n) (θ n) x s) (θ n x) /
          rateE Fam s (root Fam (N n) (θ n) x s) (θ n s)) := by
    intro x hx
    by_cases hp : pv x = μ s
    · -- the degenerate pair: local regularity
      have hμxΘ : μ s ∈ Θ x := hp ▸ hpΘ x hx
      obtain ⟨ρ1, hρ1, κ1, hκ1, L1, hR1⟩ := hReg x (μ s) hμxΘ
      obtain ⟨ρ2, hρ2, κ2, hκ2, L2, hR2⟩ := hReg s (μ s) hμsΘ
      have hRx : ∀ θ' v : ℝ, |θ' - μ s| < min ρ1 ρ2 → |v - μ s| < min ρ1 ρ2 →
          min κ1 κ2 * |v - θ'| ≤ |rateD Fam x v θ'| ∧
            |rateD Fam x v θ'| ≤ max L1 L2 * |v - θ'| := by
        intro θ' v h1 h2
        obtain ⟨e1, e2⟩ := hR1 θ' v (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _))
        exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)) e1,
          e2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
      have hRy : ∀ θ' v : ℝ, |θ' - μ s| < min ρ1 ρ2 → |v - μ s| < min ρ1 ρ2 →
          min κ1 κ2 * |v - θ'| ≤ |rateD Fam s v θ'| ∧
            |rateD Fam s v θ'| ≤ max L1 L2 * |v - θ'| := by
        intro θ' v h1 h2
        obtain ⟨e1, e2⟩ := hR2 θ' v (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _))
        exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)) e1,
          e2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
      have hfr : ∀ᶠ n in atTop, N n x = K x ∧ θ n x = μ s := by
        filter_upwards [hK x hx, hθfr x hx] with n h1 h2 using ⟨h1, h2.trans hp⟩
      -- root equations in the form of the core lemma
      have hu1 : ∀ᶠ n in atTop, root Fam (N n) (θ n) s x ∈ uIcc (θ n s) (μ s) ∧
          (N n s : ℝ) * rateD Fam s (root Fam (N n) (θ n) s x) (θ n s) +
            (K x : ℝ) * rateD Fam x (root Fam (N n) (θ n) s x) (μ s) = 0 := by
        filter_upwards [hfr] with n hfrn
        obtain ⟨h1, h2⟩ := hfrn
        obtain ⟨hix, hmx⟩ := hΘ.2.1 s _ (hθΘ n s)
        obtain ⟨hiy, hmy⟩ := hΘ.2.1 x _ (hθΘ n x)
        have := root_spec Fam (N n) (θ n) s x (hFam _ _) hix hmx (hFam _ _) hiy hmy
          (fun u hu => hΘ.2.2 s x _ (hθΘ n s) _ (hθΘ n x) u hu)
          (fun u hu => hΘ.2.2 x s _ (hθΘ n x) _ (hθΘ n s) u (by rwa [uIcc_comm]))
        rw [h2] at this; rw [h1] at this; exact this
      have hu2 : ∀ᶠ n in atTop, root Fam (N n) (θ n) x s ∈ uIcc (θ n s) (μ s) ∧
          (N n s : ℝ) * rateD Fam s (root Fam (N n) (θ n) x s) (θ n s) +
            (K x : ℝ) * rateD Fam x (root Fam (N n) (θ n) x s) (μ s) = 0 := by
        filter_upwards [hfr] with n hfrn
        obtain ⟨h1, h2⟩ := hfrn
        obtain ⟨hix, hmx⟩ := hΘ.2.1 x _ (hθΘ n x)
        obtain ⟨hiy, hmy⟩ := hΘ.2.1 s _ (hθΘ n s)
        have := root_spec Fam (N n) (θ n) x s (hFam _ _) hix hmx (hFam _ _) hiy hmy
          (fun u hu => hΘ.2.2 x s _ (hθΘ n x) _ (hθΘ n s) u hu)
          (fun u hu => hΘ.2.2 s x _ (hθΘ n s) _ (hθΘ n x) u (by rwa [uIcc_comm]))
        rw [h2] at this; rw [h1] at this
        exact ⟨by rw [uIcc_comm]; exact this.1, by linarith [this.2]⟩
      have core1 := degenerate_root_rates Fam hFam μ Θ a b hΘ x s (μ s) hμxΘ _ _ _
        (lt_min hκ1 hκ2) (lt_min hρ1 hρ2) hRx hRy (fun n => θ n s) (fun n => hθΘ n s) hlims
        (fun n => N n s) hs (K x) _ hu1 c hc
      have core2 := degenerate_root_rates Fam hFam μ Θ a b hΘ x s (μ s) hμxΘ _ _ _
        (lt_min hκ1 hκ2) (lt_min hρ1 hρ2) hRx hRy (fun n => θ n s) (fun n => hθΘ n s) hlims
        (fun n => N n s) hs (K x) _ hu2 (1 / 2) (by norm_num)
      refine ⟨?_, ?_⟩
      · filter_upwards [core1, hu1, hfr] with n hc1 hu' hfr'
        obtain ⟨h1, -⟩ := hc1
        obtain ⟨hu, -⟩ := hu'
        obtain ⟨-, hθx⟩ := hfr'
        rw [hθx, rateE_eq_ofReal' Fam hFam s _ _ (hΘ.2.2 s x _ (hθΘ n s) _ hμxΘ _ hu),
          rateE_eq_ofReal' Fam hFam x _ _ (hΘ.2.2 x s _ hμxΘ _ (hθΘ n s) _ (by rwa [uIcc_comm]))]
        exact ofReal_ratio_le _ _ c hc (EReal.toReal_nonneg (rateI_nonneg Fam x _ _ (hFam _ _))) h1
      · filter_upwards [core2, hu2, hfr] with n hc2 hu' hfr' hne
        obtain ⟨h1, h2⟩ := hc2
        obtain ⟨hu, -⟩ := hu'
        obtain ⟨-, hθx⟩ := hfr'
        rw [hθx] at hne ⊢
        rw [rateE_eq_ofReal' Fam hFam s _ _ (hΘ.2.2 s x _ (hθΘ n s) _ hμxΘ _ hu),
          rateE_eq_ofReal' Fam hFam x _ _ (hΘ.2.2 x s _ hμxΘ _ (hθΘ n s) _ (by rwa [uIcc_comm]))]
        exact one_lt_ofReal_ratio _ _ (h2 hne) h1
    · -- a frozen mean different from `μ s`
      have hbt := balance_terms_frozen Fam hFam μ Θ a b hΘ hA1 hA2 hA3 N θ x s hμs (pv x)
        (hpΘ x hx) hp (K x) (hK x hx) (hθfr x hx) (fun n => hθΘ n s) hs hlims
      refine ⟨?_, ?_⟩
      · exact (hbt.2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hc))).mono fun n h => h.le
      · exact (hbt.1.eventually (lt_mem_nhds ENNReal.one_lt_top)).mono fun n h _ => h
  have hsmall : ∀ᶠ n in atTop, ∀ x, x ≠ s →
      rateE Fam s (root Fam (N n) (θ n) s x) (θ n s) /
          rateE Fam x (root Fam (N n) (θ n) s x) (θ n x) ≤ ENNReal.ofReal c := by
    rw [eventually_all]; intro x
    by_cases hx : x = s
    · exact Eventually.of_forall fun _ h => absurd hx h
    · exact (hterms x hx).1.mono fun _ h _ => h
  have hbig : ∀ᶠ n in atTop, ∀ x, x ≠ s → θ n s ≠ θ n x →
      1 < rateE Fam x (root Fam (N n) (θ n) x s) (θ n x) /
          rateE Fam s (root Fam (N n) (θ n) x s) (θ n s) := by
    rw [eventually_all]; intro x
    by_cases hx : x = s
    · exact Eventually.of_forall fun _ h => absurd hx h
    · exact (hterms x hx).2.mono fun _ h _ => h
  have hcnt : ∀ᶠ n in atTop, ∀ x, x ≠ s → N n x < N n s := by
    rw [eventually_all]; intro x
    by_cases hx : x = s
    · exact Eventually.of_forall fun _ h => absurd hx h
    · filter_upwards [hK x hx, hs.eventually_gt_atTop (K x)] with n h1 h2 _
      simp only [N] at h1 ⊢; omega
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (honly.and (hsmall.and (hbig.and hcnt))).exists
  have hch := hxs n
  rw [hn1] at hch
  change BOLDChoice Fam (N n) (θ n) s at hch
  set A := argmaxSet (θ n)
  by_cases hcard : A.card = 1
  · obtain ⟨bb, hA⟩ := Finset.card_eq_one.1 hcard
    have hb := hch.2 bb hA
    by_cases hbs : bb = s
    · -- (12) must succeed, but every term is small
      subst hbs
      have hsum : balanceSum Fam (N n) (θ n) bb < 1 := by
        unfold balanceSum
        calc ∑ x ∈ Finset.univ.erase bb, rateE Fam bb (root Fam (N n) (θ n) bb x) (θ n bb) /
              rateE Fam x (root Fam (N n) (θ n) bb x) (θ n x)
            ≤ (Finset.univ.erase bb).card • ENNReal.ofReal c :=
              Finset.sum_le_card_nsmul _ _ _ fun x hx => hn2 x (Finset.ne_of_mem_erase hx)
          _ < 1 := by
              rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_lt_one]
              have hcard' : ((Finset.univ.erase bb).card : ℝ) ≤ M := by
                have := Finset.card_le_univ (Finset.univ.erase bb)
                rw [Fintype.card_fin] at this
                exact_mod_cast this
              have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
              calc ((Finset.univ.erase bb).card : ℝ) * c ≤ M * c :=
                    mul_le_mul_of_nonneg_right hcard' hc.le
                _ = 1 / 2 := by simp only [c]; field_simp
                _ < 1 := by norm_num
      exact (hb.2 (not_lt.2 hsum.le)).1 rfl
    · -- the frozen leader `bb` beats `s`, so (12) succeeds and `bb` is sampled
      have hbA : bb ∈ A := by rw [hA]; exact Finset.mem_singleton_self _
      have hne : θ n s ≠ θ n bb := by
        intro heq
        have hsA : s ∈ A := by
          simp only [A, argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hbA ⊢
          intro z; rw [heq]; exact hbA z
        rw [hA, Finset.mem_singleton] at hsA
        exact hbs hsA.symm
      have hgt := hn3 bb hbs hne
      have hsum : 1 < balanceSum Fam (N n) (θ n) bb := by
        unfold balanceSum
        refine lt_of_lt_of_le hgt ?_
        exact Finset.single_le_sum (f := fun x => rateE Fam bb (root Fam (N n) (θ n) bb x) (θ n bb) /
          rateE Fam x (root Fam (N n) (θ n) bb x) (θ n x)) (fun _ _ => zero_le)
          (Finset.mem_erase.2 ⟨Ne.symm hbs, Finset.mem_univ _⟩)
      exact hbs (hb.1 hsum).symm
  · -- Step 1: a tie at the top; `s` has the largest sample size
    obtain ⟨hsA, hmin⟩ := hch.1 hcard
    have h1 : 1 < A.card := by
      have h0 : 0 < A.card := Finset.card_pos.2 ⟨s, hsA⟩
      omega
    obtain ⟨y, hyA, hys⟩ := Finset.exists_mem_ne h1 s
    have := hmin y hyA
    have := hn4 y hys
    omega

