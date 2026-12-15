-- Prove2me | solution 1 for PricingStars.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:58:45.78576+00:00
-- url     : https://prove2.me/submissions/0283ab15-6fe5-4b1e-978c-113e2ca1c229

import Mathlib
import Definitions.hex_8c.hex_49.Def_PricingStars_Model

open Filter Topology

namespace PricingStars

lemma nextRating_eq (θ κ σ ψ p : ℝ) :
    nextRating θ κ σ ψ p = (1 - 2 * σ) * ψ + σ * (1 - 2 * κ) * p + σ * (θ + 1) := by
  unfold nextRating inducedReview review avgTaste cutoff; ring

lemma flowProfit_eq (κ ψ p : ℝ) : flowProfit κ ψ p = 2 * p * ψ - 2 * (1 - κ) * p ^ 2 := by
  unfold flowProfit demand cutoff; ring

lemma ratingPath_succ (θ κ σ ψ₀ : ℝ) (plan : ℕ → ℝ) (t : ℕ) :
    ratingPath θ κ σ ψ₀ plan (t + 1) = (1 - 2 * σ) * ratingPath θ κ σ ψ₀ plan t
      + σ * (1 - 2 * κ) * plan t + σ * (θ + 1) := by
  show nextRating θ κ σ (ratingPath θ κ σ ψ₀ plan t) (plan t) = _
  rw [nextRating_eq]

/-- Verification data: a quadratic value function with Bellman residual identity. -/
lemma partial_identity (θ δ κ σ e g h d c0 m : ℝ)
    (hid : ∀ x p : ℝ, (c0 + d * x + e * x ^ 2) - (2 * p * x - 2 * (1 - κ) * p ^ 2)
      - δ * (c0 + d * ((1 - 2 * σ) * x + σ * (1 - 2 * κ) * p + σ * (θ + 1))
        + e * ((1 - 2 * σ) * x + σ * (1 - 2 * κ) * p + σ * (θ + 1)) ^ 2)
      = m * (p - g * x - h) ^ 2)
    (ψ₀ : ℝ) (plan : ℕ → ℝ) (N : ℕ) :
    partialProfit θ δ κ σ ψ₀ plan N = (c0 + d * ψ₀ + e * ψ₀ ^ 2)
      - δ ^ N * (c0 + d * ratingPath θ κ σ ψ₀ plan N + e * (ratingPath θ κ σ ψ₀ plan N) ^ 2)
      - m * ∑ t ∈ Finset.range N, δ ^ t * (plan t - g * ratingPath θ κ σ ψ₀ plan t - h) ^ 2 := by
  induction N with
  | zero => simp [partialProfit, ratingPath]
  | succ N ih =>
    have h1 : partialProfit θ δ κ σ ψ₀ plan (N + 1)
        = partialProfit θ δ κ σ ψ₀ plan N + discProfit θ δ κ σ ψ₀ plan N := by
      simp [partialProfit, Finset.sum_range_succ]
    rw [h1, ih, Finset.sum_range_succ]
    have := hid (ratingPath θ κ σ ψ₀ plan N) (plan N)
    rw [ratingPath_succ]
    unfold discProfit
    rw [flowProfit_eq]
    rw [pow_succ]
    linear_combination (-(δ ^ N)) * this

section verify
variable (θ δ κ σ e g h d c0 m b : ℝ)

/-- closed form of the optimal path -/
noncomputable def xs (θ σ κ g h b ψ₀ : ℝ) (t : ℕ) : ℝ :=
  (σ * (1 - 2 * κ) * h + σ * (θ + 1)) / (1 - b) + b ^ t * (ψ₀ - (σ * (1 - 2 * κ) * h + σ * (θ + 1)) / (1 - b))

lemma xs_succ (θ σ κ g h b ψ₀ : ℝ) (hb : b = (1 - 2 * σ) + σ * (1 - 2 * κ) * g) (hb1 : b ≠ 1) (t : ℕ) :
    xs θ σ κ g h b ψ₀ (t + 1) = (1 - 2 * σ) * xs θ σ κ g h b ψ₀ t
      + σ * (1 - 2 * κ) * (g * xs θ σ κ g h b ψ₀ t + h) + σ * (θ + 1) := by
  have h1 : (1 - b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
  have hX : (σ * (1 - 2 * κ) * h + σ * (θ + 1)) / (1 - b) * (1 - b) = σ * (1 - 2 * κ) * h + σ * (θ + 1) :=
    div_mul_cancel₀ _ h1
  unfold xs
  generalize (σ * (1 - 2 * κ) * h + σ * (θ + 1)) / (1 - b) = X at hX ⊢
  rw [pow_succ]
  linear_combination hX + (X + b ^ t * (ψ₀ - X)) * hb

lemma path_eq_of_plan (θ σ κ g h b ψ₀ : ℝ) (hb : b = (1 - 2 * σ) + σ * (1 - 2 * κ) * g) (hb1 : b ≠ 1)
    (plan : ℕ → ℝ) (hplan : ∀ t, plan t = g * xs θ σ κ g h b ψ₀ t + h) :
    ∀ t, ratingPath θ κ σ ψ₀ plan t = xs θ σ κ g h b ψ₀ t := by
  intro t
  induction t with
  | zero => simp [ratingPath, xs]
  | succ t ih =>
    rw [ratingPath_succ, ih, hplan t, xs_succ θ σ κ g h b ψ₀ hb hb1]

lemma plan_eq_of_policy (θ σ κ g h b ψ₀ : ℝ) (hb : b = (1 - 2 * σ) + σ * (1 - 2 * κ) * g) (hb1 : b ≠ 1)
    (plan : ℕ → ℝ) (hplan : ∀ t, plan t = g * ratingPath θ κ σ ψ₀ plan t + h) :
    ∀ t, ratingPath θ κ σ ψ₀ plan t = xs θ σ κ g h b ψ₀ t := by
  intro t
  induction t with
  | zero => simp [ratingPath, xs]
  | succ t ih =>
    rw [ratingPath_succ, hplan t, ih, xs_succ θ σ κ g h b ψ₀ hb hb1]


lemma V_lower (c0 d e : ℝ) (he : 0 < e) (x : ℝ) : c0 - d ^ 2 / (4 * e) ≤ c0 + d * x + e * x ^ 2 := by
  have : c0 + d * x + e * x ^ 2 - (c0 - d ^ 2 / (4 * e)) = (d + 2 * e * x) ^ 2 / (4 * e) := by
    field_simp; ring
  have h2 : 0 ≤ (d + 2 * e * x) ^ 2 / (4 * e) := by positivity
  linarith

lemma flow_expand (κ g h X w : ℝ) : ∃ f0 f1 f2 : ℝ, ∀ y : ℝ,
    2 * (g * (X + y) + h) * (X + y) - 2 * (1 - κ) * (g * (X + y) + h) ^ 2 = f0 + f1 * y + f2 * y ^ 2 :=
  ⟨2 * (g * X + h) * X - 2 * (1 - κ) * (g * X + h) ^ 2,
   2 * (g * X + h) + 2 * g * X - 4 * (1 - κ) * (g * X + h) * g,
   2 * g - 2 * (1 - κ) * g ^ 2, fun y => by ring⟩

lemma verify (θ δ κ σ e g h d c0 m b : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : 0 < m) (he : 0 < e)
    (hb : b = (1 - 2 * σ) + σ * (1 - 2 * κ) * g) (hbabs : |b| < 1)
    (hid : ∀ x p : ℝ, (c0 + d * x + e * x ^ 2) - (2 * p * x - 2 * (1 - κ) * p ^ 2)
      - δ * (c0 + d * ((1 - 2 * σ) * x + σ * (1 - 2 * κ) * p + σ * (θ + 1))
        + e * ((1 - 2 * σ) * x + σ * (1 - 2 * κ) * p + σ * (θ + 1)) ^ 2)
      = m * (p - g * x - h) ^ 2) (ψ₀ : ℝ) :
    IsOptimalPlan θ δ κ σ ψ₀ (fun t => g * xs θ σ κ g h b ψ₀ t + h) ∧
    HasSum (discProfit θ δ κ σ ψ₀ (fun t => g * xs θ σ κ g h b ψ₀ t + h)) (c0 + d * ψ₀ + e * ψ₀ ^ 2) ∧
    (∀ plan' : ℕ → ℝ, IsOptimalPlan θ δ κ σ ψ₀ plan' →
      plan' = fun t => g * xs θ σ κ g h b ψ₀ t + h) := by
  have hb1 : b ≠ 1 := by
    intro h1; rw [h1] at hbabs; simp at hbabs
  have hpi := partial_identity θ δ κ σ e g h d c0 m hid ψ₀
  set X := (σ * (1 - 2 * κ) * h + σ * (θ + 1)) / (1 - b) with hXdef
  set V0 := c0 + d * ψ₀ + e * ψ₀ ^ 2 with hV0
  set Vmin := c0 - d ^ 2 / (4 * e) with hVmin
  have hδn : Tendsto (fun N : ℕ => δ ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1
  have hbn : Tendsto (fun N : ℕ => b ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hbabs
  have hxs : Tendsto (fun N : ℕ => xs θ σ κ g h b ψ₀ N) atTop (𝓝 X) := by
    have := (hbn.mul_const (ψ₀ - X)).const_add X
    simpa [xs, hXdef] using this
  have htail : Tendsto (fun N : ℕ => δ ^ N * (c0 + d * xs θ σ κ g h b ψ₀ N + e * (xs θ σ κ g h b ψ₀ N) ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => c0 + d * xs θ σ κ g h b ψ₀ N + e * (xs θ σ κ g h b ψ₀ N) ^ 2)
        atTop (𝓝 (c0 + d * X + e * X ^ 2)) :=
      (tendsto_const_nhds.add (hxs.const_mul d)).add ((hxs.pow 2).const_mul e)
    simpa using hδn.mul h1
  -- policy plan
  set pstar : ℕ → ℝ := fun t => g * xs θ σ κ g h b ψ₀ t + h with hpstar
  have hpath : ∀ t, ratingPath θ κ σ ψ₀ pstar t = xs θ σ κ g h b ψ₀ t :=
    path_eq_of_plan θ σ κ g h b ψ₀ hb hb1 pstar (fun t => rfl)
  have hpart_star : ∀ N, partialProfit θ δ κ σ ψ₀ pstar N
      = V0 - δ ^ N * (c0 + d * xs θ σ κ g h b ψ₀ N + e * (xs θ σ κ g h b ψ₀ N) ^ 2) := by
    intro N
    rw [hpi pstar N]
    have : ∑ t ∈ Finset.range N, δ ^ t * (pstar t - g * ratingPath θ κ σ ψ₀ pstar t - h) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      rw [hpath t]; simp [hpstar]
    rw [this, hpath N]; ring
  have hpart_tendsto : Tendsto (fun N => partialProfit θ δ κ σ ψ₀ pstar N) atTop (𝓝 V0) := by
    have := (tendsto_const_nhds (x := V0)).sub htail
    simpa [hpart_star] using this
  -- summability
  have hsumm : Summable (discProfit θ δ κ σ ψ₀ pstar) := by
    obtain ⟨f0, f1, f2, hf⟩ := flow_expand κ g h X 0
    have hform : discProfit θ δ κ σ ψ₀ pstar = fun t : ℕ =>
        f0 * δ ^ t + (f1 * (ψ₀ - X)) * (δ * b) ^ t + (f2 * (ψ₀ - X) ^ 2) * (δ * b ^ 2) ^ t := by
      funext t
      unfold discProfit
      rw [hpath t, flowProfit_eq]
      have := hf (b ^ t * (ψ₀ - X))
      have hx : xs θ σ κ g h b ψ₀ t = X + b ^ t * (ψ₀ - X) := rfl
      rw [hx]
      simp only [hpstar, hx]
      rw [this]
      have e1 : (b ^ 2) ^ t = (b ^ t) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [mul_pow δ b t, mul_pow δ (b ^ 2) t, e1]
      ring
    rw [hform]
    have s1 : Summable (fun t : ℕ => δ ^ t) := summable_geometric_of_lt_one hδ0.le hδ1
    have s2 : Summable (fun t : ℕ => (δ * b) ^ t) := by
      apply summable_geometric_of_abs_lt_one
      rw [abs_mul, abs_of_pos hδ0]; nlinarith [abs_nonneg b]
    have s3 : Summable (fun t : ℕ => (δ * b ^ 2) ^ t) := by
      apply summable_geometric_of_abs_lt_one
      rw [abs_mul, abs_of_pos hδ0, abs_pow]
      have : |b| ^ 2 < 1 := by nlinarith [abs_nonneg b]
      nlinarith
    exact ((s1.mul_left _).add (s2.mul_left _)).add (s3.mul_left _)
  have hsum : HasSum (discProfit θ δ κ σ ψ₀ pstar) V0 := by
    have h1 := hsumm.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N => ∑ i ∈ Finset.range N, discProfit θ δ κ σ ψ₀ pstar i) atTop (𝓝 V0) :=
      hpart_tendsto
    have := tendsto_nhds_unique h1 h2
    rw [← this]; exact hsumm.hasSum
  -- upper bound for arbitrary plans
  have hub : ∀ plan' : ℕ → ℝ, ∀ N, partialProfit θ δ κ σ ψ₀ plan' N ≤ V0 - δ ^ N * Vmin := by
    intro plan' N
    rw [hpi plan' N]
    have h1 : 0 ≤ ∑ t ∈ Finset.range N, δ ^ t * (plan' t - g * ratingPath θ κ σ ψ₀ plan' t - h) ^ 2 :=
      Finset.sum_nonneg (fun t _ => by positivity)
    have h2 := V_lower c0 d e he (ratingPath θ κ σ ψ₀ plan' N)
    have h3 : 0 ≤ δ ^ N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3, mul_nonneg hm.le h1]
  have hVminn : Tendsto (fun N : ℕ => δ ^ N * Vmin) atTop (𝓝 0) := by
    simpa using hδn.mul_const Vmin
  have hopt : IsOptimalPlan θ δ κ σ ψ₀ pstar := by
    refine ⟨V0, hsum, ?_⟩
    intro plan' ε hε
    have : ∀ᶠ N : ℕ in atTop, -(δ ^ N * Vmin) < ε := by
      have := hVminn.neg
      simp only [neg_zero] at this
      exact (this.eventually (gt_mem_nhds hε))
    filter_upwards [this] with N hN
    have := hub plan' N
    linarith
  refine ⟨hopt, hsum, ?_⟩
  -- uniqueness
  intro plan' hplan'
  obtain ⟨V', hV', hcomp⟩ := hplan'
  have hV0le : V0 ≤ V' := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have := hcomp pstar ε hε
    exact le_of_tendsto hpart_tendsto this
  set S : ℕ → ℝ := fun N => ∑ t ∈ Finset.range N, δ ^ t * (plan' t - g * ratingPath θ κ σ ψ₀ plan' t - h) ^ 2
    with hS
  have hSmono : ∀ N0 N, N0 ≤ N → S N0 ≤ S N := by
    intro N0 N hN
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
    intro t _ _; positivity
  have hSle : ∀ N, m * S N ≤ V0 - δ ^ N * Vmin - partialProfit θ δ κ σ ψ₀ plan' N := by
    intro N
    have h2 := V_lower c0 d e he (ratingPath θ κ σ ψ₀ plan' N)
    have h3 : 0 ≤ δ ^ N := by positivity
    have := hpi plan' N
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    simp only [hS]
    nlinarith
  have hlim : Tendsto (fun N => V0 - δ ^ N * Vmin - partialProfit θ δ κ σ ψ₀ plan' N) atTop
      (𝓝 (V0 - 0 - V')) :=
    (tendsto_const_nhds.sub hVminn).sub hV'.tendsto_sum_nat
  have hSzero : ∀ N0, S N0 = 0 := by
    intro N0
    have h1 : m * S N0 ≤ V0 - 0 - V' := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop N0] with N hN
      exact (mul_le_mul_of_nonneg_left (hSmono N0 N hN) hm.le).trans (hSle N)
    have h2 : 0 ≤ S N0 := Finset.sum_nonneg (fun t _ => by positivity)
    nlinarith
  have hu : ∀ t, plan' t = g * ratingPath θ κ σ ψ₀ plan' t + h := by
    intro t
    have h1 := hSzero (t + 1)
    simp only [hS, Finset.sum_range_succ] at h1
    have h2 : 0 ≤ ∑ i ∈ Finset.range t, δ ^ i * (plan' i - g * ratingPath θ κ σ ψ₀ plan' i - h) ^ 2 :=
      Finset.sum_nonneg (fun t _ => by positivity)
    have h3 : δ ^ t * (plan' t - g * ratingPath θ κ σ ψ₀ plan' t - h) ^ 2 = 0 := by
      have : 0 ≤ δ ^ t * (plan' t - g * ratingPath θ κ σ ψ₀ plan' t - h) ^ 2 := by positivity
      linarith
    have h4 : (plan' t - g * ratingPath θ κ σ ψ₀ plan' t - h) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exfalso; exact (pow_pos hδ0 t).ne' h
      · exact h
    have := pow_eq_zero_iff (two_ne_zero) |>.mp h4
    linarith
  have hpl := plan_eq_of_policy θ σ κ g h b ψ₀ hb hb1 plan' hu
  funext t
  rw [hu t, hpl t]

end verify
lemma hid_of_coeffs (δ K A B s c0 d e g h m : ℝ)
    (E1 : 2 * K - δ * e * B ^ 2 = m)
    (E2 : -2 - 2 * δ * e * A * B = -2 * m * g)
    (E3 : -δ * d * B - 2 * δ * e * B * s = -2 * m * h)
    (E4 : e - δ * e * A ^ 2 = m * g ^ 2)
    (E5 : d - δ * d * A - 2 * δ * e * A * s = 2 * m * g * h)
    (E6 : c0 - δ * c0 - δ * d * s - δ * e * s ^ 2 = m * h ^ 2) (x p : ℝ) :
    (c0 + d * x + e * x ^ 2) - (2 * p * x - 2 * K * p ^ 2)
      - δ * (c0 + d * (A * x + B * p + s) + e * (A * x + B * p + s) ^ 2)
      = m * (p - g * x - h) ^ 2 := by
  linear_combination p ^ 2 * E1 + (x * p) * E2 + p * E3 + x ^ 2 * E4 + x * E5 + E6

/-- admissible-set facts -/
lemma adm_facts (κ σ : ℝ) (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    0 < σ ∧ σ ≤ 1 ∧ σ ≤ 2 * (1 - κ) := by
  obtain ⟨h0, h1, h2, h3⟩ := hσ
  refine ⟨h0, h1, ?_⟩
  by_cases hk : 1 / 2 < κ
  · have := h2 hk; linarith
  · push_neg at hk; linarith

noncomputable def nF (δ κ σ : ℝ) : ℝ := (1 - κ) + δ * ((1 - 2 * σ) * (1 - σ - κ))
noncomputable def cF (κ σ : ℝ) : ℝ := 2 * (1 - κ) - (3 - 2 * κ) * σ
noncomputable def mpF (δ κ σ r : ℝ) : ℝ := (1 - κ) - δ * ((1 - 2 * σ) * (1 - σ - κ)) + r

lemma Wbound (δ κ σ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    |δ * ((1 - 2 * σ) * (1 - σ - κ))| < 1 - κ := by
  obtain ⟨h0, h1, h2⟩ := adm_facts κ σ hκ1 hσ
  have hK : 0 < 1 - κ := by linarith
  have ha : |1 - 2 * σ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb : |1 - σ - κ| ≤ 1 - κ := by rw [abs_le]; constructor <;> linarith
  have hab : |(1 - 2 * σ) * (1 - σ - κ)| ≤ 1 - κ := by
    rw [abs_mul]
    calc |1 - 2 * σ| * |1 - σ - κ| ≤ 1 * (1 - κ) :=
          mul_le_mul ha hb (abs_nonneg _) (by norm_num)
      _ = 1 - κ := one_mul _
  rw [abs_mul, abs_of_pos hδ0]
  nlinarith [abs_nonneg ((1 - 2 * σ) * (1 - σ - κ))]

lemma P_pos (δ κ σ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    0 < (δ * (1 - 2 * σ) ^ 2 - 1) * (δ * (κ + σ - 1) ^ 2 - (κ - 1) ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := adm_facts κ σ hκ1 hσ
  have hK : 0 < 1 - κ := by linarith
  have e1 : δ * (1 - 2 * σ) ^ 2 - 1 < 0 := by
    have : (1 - 2 * σ) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have e2 : δ * (κ + σ - 1) ^ 2 - (κ - 1) ^ 2 < 0 := by
    have : (κ + σ - 1) ^ 2 ≤ (1 - κ) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hK]
  exact mul_pos_of_neg_of_neg e1 e2

lemma P_eq (δ κ σ : ℝ) : (δ * (1 - 2 * σ) ^ 2 - 1) * (δ * (κ + σ - 1) ^ 2 - (κ - 1) ^ 2)
    = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2 := by
  unfold nF cF; ring
lemma cm_bound (δ κ σ r : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hσ : σ ∈ admissibleSet κ) (hr : 0 < r) (hr2 : r ^ 2 = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2) :
    |cF κ σ| < nF δ κ σ + r := by
  obtain ⟨h0, h1, h2⟩ := adm_facts κ σ hκ1 hσ
  have hK : 0 < 1 - κ := by linarith
  have hW := Wbound δ κ σ hδ0 hδ1 hκ1 hσ
  have hn : 0 < nF δ κ σ := by
    unfold nF; rw [abs_lt] at hW; linarith
  have hadm : σ ≤ 1 ∧ (1 / 2 < κ → σ < 1 - κ) ∧ ¬(κ = 1 / 2 ∧ σ = 1) := ⟨hσ.2.1, hσ.2.2.1, hσ.2.2.2⟩
  have hpos1 : 0 < 2 * nF δ κ σ - (1 + δ) * cF κ σ := by
    unfold nF cF
    nlinarith [mul_pos h0 hK, mul_pos h0 (sub_pos.mpr hδ1), mul_pos (mul_pos h0 h0) hδ0, mul_pos hδ0 h0]
  have hT1 : 0 < 4 * (1 - κ) - (3 - 2 * κ) * σ := by
    rcases lt_trichotomy κ (1 / 2) with hk | hk | hk
    · nlinarith
    · have : σ ≠ 1 := fun h => hadm.2.2 ⟨hk, h⟩
      have : σ < 1 := lt_of_le_of_ne h1 this
      subst hk; nlinarith
    · have := hadm.2.1 hk; nlinarith
  have hT2 : 0 ≤ (1 - σ) * (2 - σ - 2 * κ) := mul_nonneg (by linarith) (by linarith)
  have hpos2 : 0 < 2 * nF δ κ σ + (1 + δ) * cF κ σ := by
    unfold nF cF
    nlinarith [mul_pos (sub_pos.mpr hδ1) hT1, mul_nonneg hδ0.le hT2]
  rw [abs_lt]
  constructor
  · by_cases hc : -(nF δ κ σ) ≤ cF κ σ
    · linarith
    · push_neg at hc
      have hlt : (-cF κ σ - nF δ κ σ) ^ 2 < r ^ 2 := by
        rw [hr2]; nlinarith
      have : -cF κ σ - nF δ κ σ < r := by nlinarith
      linarith
  · by_cases hc : cF κ σ ≤ nF δ κ σ
    · linarith
    · push_neg at hc
      have hlt : (cF κ σ - nF δ κ σ) ^ 2 < r ^ 2 := by
        rw [hr2]; nlinarith
      have : cF κ σ - nF δ κ σ < r := by nlinarith
      linarith
lemma alg_E14 (δ K A B m mp : ℝ) (hm0 : m ≠ 0) (hmp0 : mp ≠ 0)
    (key1 : δ * B ^ 2 = (2 * K - m) * mp)
    (key4 : m * mp * (1 - δ * A ^ 2) = (mp + δ * A * B) ^ 2) :
    2 * K - δ * (1 / mp) * B ^ 2 = m ∧
    (1 / mp) - δ * (1 / mp) * A ^ 2 = m * ((1 + δ * (1 / mp) * A * B) / m) ^ 2 := by
  constructor
  · field_simp
    linear_combination (-1) * key1
  · field_simp
    linear_combination key4

noncomputable def eF (δ κ σ r : ℝ) : ℝ := 1 / mpF δ κ σ r
noncomputable def gF (δ κ σ r : ℝ) : ℝ :=
  (1 + δ * eF δ κ σ r * (1 - 2 * σ) * (σ * (1 - 2 * κ))) / (nF δ κ σ + r)
noncomputable def bF (δ κ σ r : ℝ) : ℝ := (1 - 2 * σ) + σ * (1 - 2 * κ) * gF δ κ σ r
noncomputable def dF (θ δ κ σ r : ℝ) : ℝ :=
  2 * δ * eF δ κ σ r * (σ * (θ + 1)) * bF δ κ σ r / (1 - δ * bF δ κ σ r)
noncomputable def hF (θ δ κ σ r : ℝ) : ℝ :=
  δ * (σ * (1 - 2 * κ)) * (dF θ δ κ σ r + 2 * eF δ κ σ r * (σ * (θ + 1))) / (2 * (nF δ κ σ + r))
noncomputable def c0F (θ δ κ σ r : ℝ) : ℝ :=
  (δ * (dF θ δ κ σ r * (σ * (θ + 1)) + eF δ κ σ r * (σ * (θ + 1)) ^ 2)
    + (nF δ κ σ + r) * hF θ δ κ σ r ^ 2) / (1 - δ)

structure AlgOK (δ κ σ r : ℝ) : Prop where
  hn : 0 < nF δ κ σ
  hm : 0 < nF δ κ σ + r
  hmp : 0 < mpF δ κ σ r
  he : 0 < eF δ κ σ r
  hbm : bF δ κ σ r * (nF δ κ σ + r) = cF κ σ
  hbabs : |bF δ κ σ r| < 1
  E1 : 2 * (1 - κ) - δ * eF δ κ σ r * (σ * (1 - 2 * κ)) ^ 2 = nF δ κ σ + r

lemma alg_ok (δ κ σ r : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hσ : σ ∈ admissibleSet κ) (hr : 0 < r) (hr2 : r ^ 2 = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2) :
    AlgOK δ κ σ r := by
  have hW := Wbound δ κ σ hδ0 hδ1 hκ1 hσ
  have hn : 0 < nF δ κ σ := by unfold nF; rw [abs_lt] at hW; linarith
  have hm : 0 < nF δ κ σ + r := by linarith
  have hmp : 0 < mpF δ κ σ r := by unfold mpF; rw [abs_lt] at hW; linarith
  have key1 : δ * (σ * (1 - 2 * κ)) ^ 2 = (2 * (1 - κ) - (nF δ κ σ + r)) * mpF δ κ σ r := by
    unfold nF cF mpF at *
    linear_combination hr2
  have key4 : (nF δ κ σ + r) * mpF δ κ σ r * (1 - δ * (1 - 2 * σ) ^ 2)
      = (mpF δ κ σ r + δ * (1 - 2 * σ) * (σ * (1 - 2 * κ))) ^ 2 := by
    unfold nF cF mpF at *
    linear_combination (-δ * (1 - 2 * σ) ^ 2) * hr2
  have hE := alg_E14 δ (1 - κ) (1 - 2 * σ) (σ * (1 - 2 * κ)) (nF δ κ σ + r) (mpF δ κ σ r)
    hm.ne' hmp.ne' key1 key4
  have E1 : 2 * (1 - κ) - δ * eF δ κ σ r * (σ * (1 - 2 * κ)) ^ 2 = nF δ κ σ + r := hE.1
  have hgm : gF δ κ σ r * (nF δ κ σ + r)
      = 1 + δ * eF δ κ σ r * (1 - 2 * σ) * (σ * (1 - 2 * κ)) := by
    unfold gF; field_simp
  have hbm : bF δ κ σ r * (nF δ κ σ + r) = cF κ σ := by
    unfold bF
    have : ((1 - 2 * σ) + σ * (1 - 2 * κ) * gF δ κ σ r) * (nF δ κ σ + r)
        = (1 - 2 * σ) * (nF δ κ σ + r) + σ * (1 - 2 * κ) * (gF δ κ σ r * (nF δ κ σ + r)) := by ring
    rw [this, hgm]
    unfold cF
    linear_combination (-(1 - 2 * σ)) * E1
  have hc := cm_bound δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hbabs : |bF δ κ σ r| < 1 := by
    by_contra hcon
    push_neg at hcon
    have : |cF κ σ| = |bF δ κ σ r| * (nF δ κ σ + r) := by
      rw [← hbm, abs_mul, abs_of_pos hm]
    nlinarith
  have he : 0 < eF δ κ σ r := by unfold eF; positivity
  exact ⟨hn, hm, hmp, he, hbm, hbabs, E1⟩

lemma alg_hid (θ δ κ σ r : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hσ : σ ∈ admissibleSet κ) (hr : 0 < r) (hr2 : r ^ 2 = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2) :
    ∀ x p : ℝ, (c0F θ δ κ σ r + dF θ δ κ σ r * x + eF δ κ σ r * x ^ 2) - (2 * p * x - 2 * (1 - κ) * p ^ 2)
      - δ * (c0F θ δ κ σ r + dF θ δ κ σ r * ((1 - 2 * σ) * x + σ * (1 - 2 * κ) * p + σ * (θ + 1))
        + eF δ κ σ r * ((1 - 2 * σ) * x + σ * (1 - 2 * κ) * p + σ * (θ + 1)) ^ 2)
      = (nF δ κ σ + r) * (p - gF δ κ σ r * x - hF θ δ κ σ r) ^ 2 := by
  have ok := alg_ok δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hmp := ok.hmp
  have hW := Wbound δ κ σ hδ0 hδ1 hκ1 hσ
  have key4 : (nF δ κ σ + r) * mpF δ κ σ r * (1 - δ * (1 - 2 * σ) ^ 2)
      = (mpF δ κ σ r + δ * (1 - 2 * σ) * (σ * (1 - 2 * κ))) ^ 2 := by
    unfold nF cF mpF at *
    linear_combination (-δ * (1 - 2 * σ) ^ 2) * hr2
  have key1 : δ * (σ * (1 - 2 * κ)) ^ 2 = (2 * (1 - κ) - (nF δ κ σ + r)) * mpF δ κ σ r := by
    unfold nF cF mpF at *
    linear_combination hr2
  have hE := alg_E14 δ (1 - κ) (1 - 2 * σ) (σ * (1 - 2 * κ)) (nF δ κ σ + r) (mpF δ κ σ r)
    ok.hm.ne' hmp.ne' key1 key4
  have hm0 := ok.hm.ne'
  have hb1 : 1 - δ * bF δ κ σ r ≠ 0 := by
    have := ok.hbabs
    rw [abs_lt] at this
    nlinarith [this.1, this.2]
  have hgm : gF δ κ σ r * (nF δ κ σ + r)
      = 1 + δ * eF δ κ σ r * (1 - 2 * σ) * (σ * (1 - 2 * κ)) := by
    unfold gF; field_simp
  intro x p
  apply hid_of_coeffs δ (1 - κ) (1 - 2 * σ) (σ * (1 - 2 * κ)) (σ * (θ + 1))
    (c0F θ δ κ σ r) (dF θ δ κ σ r) (eF δ κ σ r) (gF δ κ σ r) (hF θ δ κ σ r) (nF δ κ σ + r)
  · exact ok.E1
  · linear_combination 2 * hgm
  · unfold hF; field_simp; ring
  · exact hE.2
  · have hdd : dF θ δ κ σ r * (1 - δ * bF δ κ σ r) = 2 * δ * eF δ κ σ r * (σ * (θ + 1)) * bF δ κ σ r := by
      unfold dF; field_simp
    have hh : 2 * (nF δ κ σ + r) * hF θ δ κ σ r
        = δ * (σ * (1 - 2 * κ)) * (dF θ δ κ σ r + 2 * eF δ κ σ r * (σ * (θ + 1))) := by
      unfold hF; field_simp
    have hbdef : bF δ κ σ r = (1 - 2 * σ) + σ * (1 - 2 * κ) * gF δ κ σ r := rfl
    rw [hbdef] at hdd
    linear_combination hdd - (gF δ κ σ r) * hh
  · have hc0 : c0F θ δ κ σ r * (1 - δ) = δ * (dF θ δ κ σ r * (σ * (θ + 1)) + eF δ κ σ r * (σ * (θ + 1)) ^ 2)
        + (nF δ κ σ + r) * hF θ δ κ σ r ^ 2 := by
      have hd1 : (1 - δ) ≠ 0 := ne_of_gt (by linarith)
      unfold c0F; field_simp
    linear_combination hc0
lemma r_facts (δ κ σ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    0 < Real.sqrt ((δ * (1 - 2 * σ) ^ 2 - 1) * (δ * (κ + σ - 1) ^ 2 - (κ - 1) ^ 2)) ∧
    Real.sqrt ((δ * (1 - 2 * σ) ^ 2 - 1) * (δ * (κ + σ - 1) ^ 2 - (κ - 1) ^ 2)) ^ 2
      = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2 := by
  have hP := P_pos δ κ σ hδ0 hδ1 hκ1 hσ
  refine ⟨Real.sqrt_pos.2 hP, ?_⟩
  rw [Real.sq_sqrt hP.le, P_eq]

lemma b_eq (δ κ σ r : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hσ : σ ∈ admissibleSet κ) (hr : 0 < r) (hr2 : r ^ 2 = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2) :
    (1 - κ + δ * (2 * σ - 1) * (κ + σ - 1) - r) /
      (δ * (2 * (1 - κ) - (3 - 2 * κ) * σ)) = bF δ κ σ r := by
  have ok := alg_ok δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hn : 1 - κ + δ * (2 * σ - 1) * (κ + σ - 1) = nF δ κ σ := by unfold nF; ring
  have hc : δ * (2 * (1 - κ) - (3 - 2 * κ) * σ) = δ * cF κ σ := by unfold cF; ring
  rw [hn, hc]
  have hm := ok.hm
  by_cases h0 : cF κ σ = 0
  · have : bF δ κ σ r * (nF δ κ σ + r) = 0 := by rw [ok.hbm]; exact h0
    have hb0 : bF δ κ σ r = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hm.ne'
    rw [h0, hb0]; simp
  · rw [div_eq_iff (mul_ne_zero hδ0.ne' h0)]
    have hb := ok.hbm
    have : nF δ κ σ - r = bF δ κ σ r * (δ * cF κ σ) := by
      have hmne : nF δ κ σ + r ≠ 0 := hm.ne'
      apply mul_right_cancel₀ hmne
      calc (nF δ κ σ - r) * (nF δ κ σ + r) = nF δ κ σ ^ 2 - r ^ 2 := by ring
        _ = δ * cF κ σ ^ 2 := by rw [hr2]; ring
        _ = bF δ κ σ r * (δ * cF κ σ) * (nF δ κ σ + r) := by
          linear_combination (-(δ * cF κ σ)) * hb
    exact this

lemma a_eq (θ δ κ σ r : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hσ : σ ∈ admissibleSet κ) (hr : 0 < r) (hr2 : r ^ 2 = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2) :
    σ * (θ + 1) * (δ * (3 - 2 * κ) * σ + 2 * (1 - δ) * (1 - κ)) /
      (2 * δ * σ ^ 2 + (1 - κ) * (1 - δ) + r)
      = σ * (1 - 2 * κ) * hF θ δ κ σ r + σ * (θ + 1) := by
  have ok := alg_ok δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hm := ok.hm
  have hbabs := ok.hbabs
  rw [abs_lt] at hbabs
  have hb1 : 1 - δ * bF δ κ σ r ≠ 0 := by nlinarith [hbabs.1, hbabs.2]
  have hbm := ok.hbm
  have hden : 2 * δ * σ ^ 2 + (1 - κ) * (1 - δ) + r = (nF δ κ σ + r) - δ * cF κ σ := by
    unfold nF cF; ring
  have hden_pos : 0 < 2 * δ * σ ^ 2 + (1 - κ) * (1 - δ) + r := by
    rw [hden]
    have : (nF δ κ σ + r) - δ * cF κ σ = (nF δ κ σ + r) * (1 - δ * bF δ κ σ r) := by
      linear_combination δ * hbm
    rw [this]
    apply mul_pos hm; nlinarith [hbabs.1, hbabs.2]
  rw [div_eq_iff hden_pos.ne']
  have hdd : dF θ δ κ σ r * (1 - δ * bF δ κ σ r)
      = 2 * δ * eF δ κ σ r * (σ * (θ + 1)) * bF δ κ σ r := by
    unfold dF; field_simp
  have hh : 2 * (nF δ κ σ + r) * hF θ δ κ σ r
      = δ * (σ * (1 - 2 * κ)) * (dF θ δ κ σ r + 2 * eF δ κ σ r * (σ * (θ + 1))) := by
    unfold hF; field_simp
  have hE1 := ok.E1
  -- h * (m * (1 - δ b)) = δ B e s
  have hh2 : hF θ δ κ σ r * ((nF δ κ σ + r) * (1 - δ * bF δ κ σ r))
      = δ * (σ * (1 - 2 * κ)) * eF δ κ σ r * (σ * (θ + 1)) := by
    have : 2 * (hF θ δ κ σ r * ((nF δ κ σ + r) * (1 - δ * bF δ κ σ r)))
        = 2 * (δ * (σ * (1 - 2 * κ)) * eF δ κ σ r * (σ * (θ + 1))) := by
      linear_combination (1 - δ * bF δ κ σ r) * hh + δ * (σ * (1 - 2 * κ)) * hdd
    linarith
  rw [hden]
  have hmd : (nF δ κ σ + r) - δ * cF κ σ = (nF δ κ σ + r) * (1 - δ * bF δ κ σ r) := by
    linear_combination δ * hbm
  rw [hmd]
  have hnum : σ * (θ + 1) * (δ * (3 - 2 * κ) * σ + 2 * (1 - δ) * (1 - κ))
      = σ * (θ + 1) * (2 * (1 - κ) - δ * cF κ σ) := by unfold cF; ring
  rw [hnum]
  have hmb : (nF δ κ σ + r) * bF δ κ σ r = cF κ σ := by rw [mul_comm]; exact hbm
  linear_combination (σ * (θ + 1)) * hE1 + (σ * (θ + 1) * δ) * hmb - (σ * (1 - 2 * κ)) * hh2
/-- bundled consequence used by both main theorems -/
lemma main_data (θ δ κ σ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    ∃ r : ℝ, 0 < r ∧ r = Real.sqrt ((δ * (1 - 2 * σ) ^ 2 - 1) * (δ * (κ + σ - 1) ^ 2 - (κ - 1) ^ 2)) ∧
      r ^ 2 = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2 ∧
      (∀ ψ₀ : ℝ, IsOptimalPlan θ δ κ σ ψ₀ (fun t => gF δ κ σ r * xs θ σ κ (gF δ κ σ r) (hF θ δ κ σ r)
          (bF δ κ σ r) ψ₀ t + hF θ δ κ σ r) ∧
        HasSum (discProfit θ δ κ σ ψ₀ (fun t => gF δ κ σ r * xs θ σ κ (gF δ κ σ r) (hF θ δ κ σ r)
          (bF δ κ σ r) ψ₀ t + hF θ δ κ σ r))
          (c0F θ δ κ σ r + dF θ δ κ σ r * ψ₀ + eF δ κ σ r * ψ₀ ^ 2) ∧
        ∀ plan' : ℕ → ℝ, IsOptimalPlan θ δ κ σ ψ₀ plan' →
          plan' = fun t => gF δ κ σ r * xs θ σ κ (gF δ κ σ r) (hF θ δ κ σ r)
            (bF δ κ σ r) ψ₀ t + hF θ δ κ σ r) := by
  obtain ⟨hr, hr2⟩ := r_facts δ κ σ hδ0 hδ1 hκ1 hσ
  refine ⟨_, hr, rfl, hr2, ?_⟩
  intro ψ₀
  have ok := alg_ok δ κ σ _ hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  exact verify θ δ κ σ (eF δ κ σ _) (gF δ κ σ _) (hF θ δ κ σ _) (dF θ δ κ σ _) (c0F θ δ κ σ _)
    (nF δ κ σ + _) (bF δ κ σ _) hδ0 hδ1 ok.hm ok.he rfl ok.hbabs
    (alg_hid θ δ κ σ _ hδ0 hδ1 hκ0 hκ1 hσ hr hr2) ψ₀

lemma opl_main (θ δ κ σ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    let r := Real.sqrt ((δ * (1 - 2 * σ) ^ 2 - 1) * (δ * (κ + σ - 1) ^ 2 - (κ - 1) ^ 2))
    let a := σ * (θ + 1) * (δ * (3 - 2 * κ) * σ + 2 * (1 - δ) * (1 - κ)) /
      (2 * δ * σ ^ 2 + (1 - κ) * (1 - δ) + r)
    let b := (1 - κ + δ * (2 * σ - 1) * (κ + σ - 1) - r) /
      (δ * (2 * (1 - κ) - (3 - 2 * κ) * σ))
    |b| < 1 ∧
    (∀ ψ₀ : ℝ, ∃! plan : ℕ → ℝ, IsOptimalPlan θ δ κ σ ψ₀ plan) ∧
    (∀ (ψ₀ : ℝ) (plan : ℕ → ℝ), IsOptimalPlan θ δ κ σ ψ₀ plan →
      ∀ t : ℕ, ratingPath θ κ σ ψ₀ plan (t + 1) = a + b * ratingPath θ κ σ ψ₀ plan t) ∧
    ∃ c d e : ℝ, ∀ (ψ₀ : ℝ) (plan : ℕ → ℝ), IsOptimalPlan θ δ κ σ ψ₀ plan →
      HasSum (discProfit θ δ κ σ ψ₀ plan) (c + d * ψ₀ + e * ψ₀ ^ 2) := by
  intro r a b
  obtain ⟨r', hr, hrr, hr2, hmain⟩ := main_data θ δ κ σ hδ0 hδ1 hκ0 hκ1 hσ
  have hrr' : r = r' := hrr.symm
  have hbb : b = bF δ κ σ r' := by
    show _ = _
    rw [← hrr']; exact b_eq δ κ σ r (hδ0) hδ1 hκ0 hκ1 hσ (by rw [hrr']; exact hr) (by rw [hrr']; exact hr2)
  have haa : a = σ * (1 - 2 * κ) * hF θ δ κ σ r' + σ * (θ + 1) := by
    show _ = _
    rw [← hrr']; exact a_eq θ δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ (by rw [hrr']; exact hr) (by rw [hrr']; exact hr2)
  have ok := alg_ok δ κ σ r' hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hb1 : bF δ κ σ r' ≠ 1 := by
    intro h1; have := ok.hbabs; rw [h1] at this; simp at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbb]; exact ok.hbabs
  · intro ψ₀
    obtain ⟨h1, h2, h3⟩ := hmain ψ₀
    exact ⟨_, h1, fun y hy => h3 y hy⟩
  · intro ψ₀ plan hplan
    obtain ⟨h1, h2, h3⟩ := hmain ψ₀
    have hp := h3 plan hplan
    have hb' : bF δ κ σ r' = (1 - 2 * σ) + σ * (1 - 2 * κ) * gF δ κ σ r' := rfl
    have hpath := path_eq_of_plan θ σ κ (gF δ κ σ r') (hF θ δ κ σ r') (bF δ κ σ r') ψ₀ hb' hb1 plan
      (fun t => by rw [hp])
    intro t
    rw [ratingPath_succ, hpath t, hp, haa, hbb, hb']
    ring
  · refine ⟨c0F θ δ κ σ r', dF θ δ κ σ r', eF δ κ σ r', ?_⟩
    intro ψ₀ plan hplan
    obtain ⟨h1, h2, h3⟩ := hmain ψ₀
    rw [h3 plan hplan]; exact h2

noncomputable def PsiF (θ δ κ σ : ℝ) : ℝ :=
  (θ + 1) * (2 * (1 - δ) * (1 - κ) + δ * σ * (3 - 2 * κ)) / (4 * δ * σ + (1 - δ) * (3 - 2 * κ))
noncomputable def ppF (θ δ κ σ : ℝ) : ℝ :=
  (θ + 1) * ((1 - δ) + 2 * δ * σ) / (4 * δ * σ + (1 - δ) * (3 - 2 * κ))

lemma D_pos (δ κ σ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ1 : κ < 1) (hσ0 : 0 < σ) :
    0 < 4 * δ * σ + (1 - δ) * (3 - 2 * κ) := by
  have : 0 < 3 - 2 * κ := by linarith
  have := mul_pos (sub_pos.mpr hδ1) this
  nlinarith [mul_pos hδ0 hσ0]

lemma F1 (θ δ κ σ : ℝ) (hD : 0 < 4 * δ * σ + (1 - δ) * (3 - 2 * κ)) :
    PsiF θ δ κ σ = (1 - 2 * σ) * PsiF θ δ κ σ + σ * (1 - 2 * κ) * ppF θ δ κ σ + σ * (θ + 1) := by
  obtain ⟨D, hDd⟩ : ∃ D, D = 4 * δ * σ + (1 - δ) * (3 - 2 * κ) := ⟨_, rfl⟩
  rw [← hDd] at hD
  have hD' := hD.ne'
  unfold PsiF ppF
  rw [← hDd]
  field_simp
  subst hDd
  ring

lemma F2 (θ δ κ σ : ℝ) (hD : 0 < 4 * δ * σ + (1 - δ) * (3 - 2 * κ)) :
    2 * PsiF θ δ κ σ = (1 - 2 * κ) * ppF θ δ κ σ + θ + 1 := by
  obtain ⟨D, hDd⟩ : ∃ D, D = 4 * δ * σ + (1 - δ) * (3 - 2 * κ) := ⟨_, rfl⟩
  rw [← hDd] at hD
  have hD' := hD.ne'
  unfold PsiF ppF
  rw [← hDd]
  field_simp
  subst hDd
  ring

lemma gh_fixed (θ δ κ σ r : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hσ : σ ∈ admissibleSet κ) (hr : 0 < r) (hr2 : r ^ 2 = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2) :
    gF δ κ σ r * PsiF θ δ κ σ + hF θ δ κ σ r = ppF θ δ κ σ := by
  have ok := alg_ok δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hD := D_pos δ κ σ hδ0 hδ1 hκ1 hσ.1
  have hm := ok.hm
  have hmp := ok.hmp
  have hbabs := ok.hbabs
  rw [abs_lt] at hbabs
  have hbm := ok.hbm
  have hmd : (nF δ κ σ + r) - δ * cF κ σ = (nF δ κ σ + r) * (1 - δ * bF δ κ σ r) := by
    linear_combination δ * hbm
  have hmdpos : 0 < (nF δ κ σ + r) - δ * cF κ σ := by
    rw [hmd]; apply mul_pos hm; nlinarith [hbabs.1, hbabs.2]
  have hb1 : 1 - δ * bF δ κ σ r ≠ 0 := by nlinarith [hbabs.1, hbabs.2]
  have hdd : dF θ δ κ σ r * (1 - δ * bF δ κ σ r)
      = 2 * δ * eF δ κ σ r * (σ * (θ + 1)) * bF δ κ σ r := by
    unfold dF; field_simp
  have hh : 2 * (nF δ κ σ + r) * hF θ δ κ σ r
      = δ * (σ * (1 - 2 * κ)) * (dF θ δ κ σ r + 2 * eF δ κ σ r * (σ * (θ + 1))) := by
    unfold hF; field_simp
  have hh2 : hF θ δ κ σ r * ((nF δ κ σ + r) * (1 - δ * bF δ κ σ r))
      = δ * (σ * (1 - 2 * κ)) * eF δ κ σ r * (σ * (θ + 1)) := by
    have : 2 * (hF θ δ κ σ r * ((nF δ κ σ + r) * (1 - δ * bF δ κ σ r)))
        = 2 * (δ * (σ * (1 - 2 * κ)) * eF δ κ σ r * (σ * (θ + 1))) := by
      linear_combination (1 - δ * bF δ κ σ r) * hh + δ * (σ * (1 - 2 * κ)) * hdd
    linarith
  rw [← hmd] at hh2
  have hh' : hF θ δ κ σ r = δ * (σ * (1 - 2 * κ)) * (σ * (θ + 1)) /
      (mpF δ κ σ r * ((nF δ κ σ + r) - δ * cF κ σ)) := by
    rw [eq_div_iff (mul_pos hmp hmdpos).ne']
    unfold eF at hh2
    field_simp at hh2 ⊢
    linear_combination hh2
  have hg' : gF δ κ σ r = (mpF δ κ σ r + δ * (1 - 2 * σ) * (σ * (1 - 2 * κ))) /
      ((nF δ κ σ + r) * mpF δ κ σ r) := by
    unfold gF eF; field_simp
  rw [hg', hh']
  obtain ⟨D, hDd⟩ : ∃ D, D = 4 * δ * σ + (1 - δ) * (3 - 2 * κ) := ⟨_, rfl⟩
  rw [← hDd] at hD
  have hD' := hD.ne'
  have hP : PsiF θ δ κ σ * D = (θ + 1) * (2 * (1 - δ) * (1 - κ) + δ * σ * (3 - 2 * κ)) := by
    unfold PsiF; rw [← hDd]; field_simp
  have hp : ppF θ δ κ σ * D = (θ + 1) * ((1 - δ) + 2 * δ * σ) := by
    unfold ppF; rw [← hDd]; field_simp
  have key : ppF θ δ κ σ * ((nF δ κ σ + r) * mpF δ κ σ r * ((nF δ κ σ + r) - δ * cF κ σ))
      = PsiF θ δ κ σ * ((mpF δ κ σ r + δ * (1 - 2 * σ) * (σ * (1 - 2 * κ)))
          * ((nF δ κ σ + r) - δ * cF κ σ))
        + δ * (σ * (1 - 2 * κ)) * (σ * (θ + 1)) * (nF δ κ σ + r) := by
    have h0 : D * (ppF θ δ κ σ * ((nF δ κ σ + r) * mpF δ κ σ r * ((nF δ κ σ + r) - δ * cF κ σ))
      - (PsiF θ δ κ σ * ((mpF δ κ σ r + δ * (1 - 2 * σ) * (σ * (1 - 2 * κ)))
          * ((nF δ κ σ + r) - δ * cF κ σ))
        + δ * (σ * (1 - 2 * κ)) * (σ * (θ + 1)) * (nF δ κ σ + r))) = 0 := by
      subst hDd
      unfold nF cF mpF at *
      linear_combination ((1 - κ + δ * ((1 - 2 * σ) * (1 - σ - κ)) + r) * ((1 - κ) - δ * ((1 - 2 * σ) * (1 - σ - κ)) + r) * ((1 - κ + δ * ((1 - 2 * σ) * (1 - σ - κ)) + r) - δ * (2 * (1 - κ) - (3 - 2 * κ) * σ))) * hp - (((1 - κ) - δ * ((1 - 2 * σ) * (1 - σ - κ)) + r + δ * (1 - 2 * σ) * (σ * (1 - 2 * κ))) * ((1 - κ + δ * ((1 - 2 * σ) * (1 - σ - κ)) + r) - δ * (2 * (1 - κ) - (3 - 2 * κ) * σ))) * hP + (θ + 1) * (2*δ^2*κ*σ - δ^2*κ + 4*δ^2*σ^3 - 2*δ^2*σ^2 - 2*δ^2*σ + δ^2 - 4*δ*κ*σ + 2*δ*κ + 2*δ*r*σ - δ*r + 2*δ*σ^2 + 3*δ*σ - 2*δ - κ + r + 1) * hr2
    have := (mul_eq_zero.mp h0).resolve_left hD'
    linarith
  have hmdne : (nF δ κ σ + r) - δ * cF κ σ ≠ 0 := hmdpos.ne'
  rw [div_mul_eq_mul_div, div_add_div _ _ (mul_ne_zero hm.ne' hmp.ne') (mul_ne_zero hmp.ne' hmdne),
    div_eq_iff (mul_ne_zero (mul_ne_zero hm.ne' hmp.ne') (mul_ne_zero hmp.ne' hmdne))]
  linear_combination (-(mpF δ κ σ r)) * key

lemma inf_mu (κ ψ p μ ω : ℝ) (h : IsInference κ ψ p μ ω) : μ = p - cutoff κ ψ p := by
  obtain ⟨h1, h2⟩ := h
  unfold review avgTaste at h1
  unfold utility at h2
  unfold cutoff
  have : ω = p - μ := by linarith
  subst this
  linarith

lemma xs_tendsto (θ σ κ g h b ψ₀ : ℝ) (hbabs : |b| < 1) :
    Tendsto (xs θ σ κ g h b ψ₀) atTop (𝓝 ((σ * (1 - 2 * κ) * h + σ * (θ + 1)) / (1 - b))) := by
  have hbn : Tendsto (fun N : ℕ => b ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hbabs
  have := (hbn.mul_const (ψ₀ - (σ * (1 - 2 * κ) * h + σ * (θ + 1)) / (1 - b))).const_add
    ((σ * (1 - 2 * κ) * h + σ * (θ + 1)) / (1 - b))
  rw [zero_mul, add_zero] at this
  exact this

lemma X_eq (θ δ κ σ r : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hσ : σ ∈ admissibleSet κ) (hr : 0 < r) (hr2 : r ^ 2 = nF δ κ σ ^ 2 - δ * cF κ σ ^ 2) :
    (σ * (1 - 2 * κ) * hF θ δ κ σ r + σ * (θ + 1)) / (1 - bF δ κ σ r) = PsiF θ δ κ σ := by
  have ok := alg_ok δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hD := D_pos δ κ σ hδ0 hδ1 hκ1 hσ.1
  have hgh := gh_fixed θ δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have h1 := F1 θ δ κ σ hD
  have hbabs := ok.hbabs
  rw [abs_lt] at hbabs
  have hb1 : 1 - bF δ κ σ r ≠ 0 := (sub_pos.mpr hbabs.2).ne'
  rw [div_eq_iff hb1]
  have hb' : bF δ κ σ r = (1 - 2 * σ) + σ * (1 - 2 * κ) * gF δ κ σ r := rfl
  rw [hb']
  linear_combination (-1) * h1 + (σ * (1 - 2 * κ)) * hgh

lemma prop_main (θ δ κ σ : ℝ) (hθ : -1 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    let Ψ := (θ + 1) * (2 * (1 - δ) * (1 - κ) + δ * σ * (3 - 2 * κ)) /
      (4 * δ * σ + (1 - δ) * (3 - 2 * κ))
    let p := (θ + 1) * ((1 - δ) + 2 * δ * σ) / (4 * δ * σ + (1 - δ) * (3 - 2 * κ))
    IsLongRunOutcome θ δ κ σ Ψ p ∧
    (∀ ψ₀ : ℝ, ∃! plan : ℕ → ℝ, IsOptimalPlan θ δ κ σ ψ₀ plan) ∧
    (∀ (ψ₀ : ℝ) (plan : ℕ → ℝ) (μ ω : ℕ → ℝ), IsOptimalPlan θ δ κ σ ψ₀ plan →
      (∀ t, IsInference κ (ratingPath θ κ σ ψ₀ plan t) (plan t) (μ t) (ω t)) →
      Tendsto μ atTop (𝓝 θ)) ∧
    (IsOptimalPlan θ δ κ σ Ψ (fun _ => p) ∧ (∀ t, ratingPath θ κ σ Ψ (fun _ => p) t = Ψ) ∧
      ∀ μ ω : ℝ, IsInference κ Ψ p μ ω → μ = θ) := by
  intro Ψ p
  have hΨ : Ψ = PsiF θ δ κ σ := rfl
  have hp : p = ppF θ δ κ σ := rfl
  obtain ⟨r, hr, hrr, hr2, hmain⟩ := main_data θ δ κ σ hδ0 hδ1 hκ0 hκ1 hσ
  have ok := alg_ok δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hD := D_pos δ κ σ hδ0 hδ1 hκ1 hσ.1
  have hb1 : bF δ κ σ r ≠ 1 := by
    intro h1; have := ok.hbabs; rw [h1] at this; simp at this
  have hb' : bF δ κ σ r = (1 - 2 * σ) + σ * (1 - 2 * κ) * gF δ κ σ r := rfl
  have hX := X_eq θ δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hgh := gh_fixed θ δ κ σ r hδ0 hδ1 hκ0 hκ1 hσ hr hr2
  have hF2 := F2 θ δ κ σ hD
  -- the key limit facts for any optimal plan
  have hopt : ∀ ψ₀ plan, IsOptimalPlan θ δ κ σ ψ₀ plan →
      (∀ t, plan t = gF δ κ σ r * xs θ σ κ (gF δ κ σ r) (hF θ δ κ σ r) (bF δ κ σ r) ψ₀ t
        + hF θ δ κ σ r) := by
    intro ψ₀ plan hplan t
    have := (hmain ψ₀).2.2 plan hplan
    rw [this]
  have hlim : ∀ ψ₀ plan, IsOptimalPlan θ δ κ σ ψ₀ plan →
      Tendsto (ratingPath θ κ σ ψ₀ plan) atTop (𝓝 (PsiF θ δ κ σ)) ∧
      Tendsto plan atTop (𝓝 (ppF θ δ κ σ)) := by
    intro ψ₀ plan hplan
    have hpl := hopt ψ₀ plan hplan
    have hpath := path_eq_of_plan θ σ κ (gF δ κ σ r) (hF θ δ κ σ r) (bF δ κ σ r) ψ₀ hb' hb1 plan hpl
    have hxs := xs_tendsto θ σ κ (gF δ κ σ r) (hF θ δ κ σ r) (bF δ κ σ r) ψ₀ ok.hbabs
    rw [hX] at hxs
    have e1 : ratingPath θ κ σ ψ₀ plan = xs θ σ κ (gF δ κ σ r) (hF θ δ κ σ r) (bF δ κ σ r) ψ₀ := funext hpath
    refine ⟨by rw [e1]; exact hxs, ?_⟩
    have : plan = fun t => gF δ κ σ r * xs θ σ κ (gF δ κ σ r) (hF θ δ κ σ r) (bF δ κ σ r) ψ₀ t
        + hF θ δ κ σ r := funext hpl
    rw [this, ← hgh]
    exact (hxs.const_mul _).add_const _
  have hμ : ∀ ψ₀ plan (μ ω : ℕ → ℝ), IsOptimalPlan θ δ κ σ ψ₀ plan →
      (∀ t, IsInference κ (ratingPath θ κ σ ψ₀ plan t) (plan t) (μ t) (ω t)) →
      Tendsto μ atTop (𝓝 θ) := by
    intro ψ₀ plan μ ω hplan hinf
    obtain ⟨h1, h2⟩ := hlim ψ₀ plan hplan
    have : μ = fun t => plan t - cutoff κ (ratingPath θ κ σ ψ₀ plan t) (plan t) :=
      funext fun t => inf_mu _ _ _ _ _ (hinf t)
    rw [this]
    have h3 : Tendsto (fun t => plan t - cutoff κ (ratingPath θ κ σ ψ₀ plan t) (plan t)) atTop
        (𝓝 (ppF θ δ κ σ - cutoff κ (PsiF θ δ κ σ) (ppF θ δ κ σ))) := by
      unfold cutoff
      exact h2.sub (((tendsto_const_nhds).sub ((h1.sub ((h2.mul_const (1 - κ)))).const_mul 2)))
    have h4 : ppF θ δ κ σ - cutoff κ (PsiF θ δ κ σ) (ppF θ δ κ σ) = θ := by
      unfold cutoff; linarith
    rwa [h4] at h3
  have hμ0 : ∀ μ ω : ℝ, IsInference κ (PsiF θ δ κ σ) (ppF θ δ κ σ) μ ω → μ = θ := by
    intro μ ω h
    rw [inf_mu _ _ _ _ _ h]
    unfold cutoff; linarith
  refine ⟨⟨?_, ?_⟩, ?_, hμ, ?_⟩
  · intro ψ₀; exact ⟨_, (hmain ψ₀).1⟩
  · exact hlim
  · intro ψ₀
    exact ⟨_, (hmain ψ₀).1, fun y hy => (hmain ψ₀).2.2 y hy⟩
  · -- stationary equilibrium
    have hxsΨ : ∀ t, xs θ σ κ (gF δ κ σ r) (hF θ δ κ σ r) (bF δ κ σ r) (PsiF θ δ κ σ) t
        = PsiF θ δ κ σ := by
      intro t; unfold xs; rw [hX]; ring
    have hpl : (fun t => gF δ κ σ r * xs θ σ κ (gF δ κ σ r) (hF θ δ κ σ r) (bF δ κ σ r)
        (PsiF θ δ κ σ) t + hF θ δ κ σ r) = fun _ => ppF θ δ κ σ := by
      funext t; rw [hxsΨ t, hgh]
    have hopt' := (hmain (PsiF θ δ κ σ)).1
    rw [hpl] at hopt'
    refine ⟨hopt', ?_, hμ0⟩
    intro t
    show ratingPath θ κ σ (PsiF θ δ κ σ) (fun _ => ppF θ δ κ σ) t = PsiF θ δ κ σ
    have := path_eq_of_plan θ σ κ (gF δ κ σ r) (hF θ δ κ σ r) (bF δ κ σ r) (PsiF θ δ κ σ) hb' hb1
      (fun _ => ppF θ δ κ σ) (fun t => by rw [hxsΨ t, hgh]) t
    rw [this, hxsΨ t]

lemma prop_lr (θ δ κ σ : ℝ) (hθ : -1 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) (hσ : σ ∈ admissibleSet κ) :
    IsLongRunOutcome θ δ κ σ (PsiF θ δ κ σ) (ppF θ δ κ σ) := by
  obtain ⟨h1, -⟩ := prop_main θ δ κ σ hθ hδ0 hδ1 hκ0 hκ1 hσ
  exact h1

lemma lr_unique (θ δ κ σ Ψ p Ψ' p' : ℝ) (h1 : IsLongRunOutcome θ δ κ σ Ψ p)
    (h2 : IsLongRunOutcome θ δ κ σ Ψ' p') : Ψ = Ψ' ∧ p = p' := by
  obtain ⟨plan, hplan⟩ := h1.1 0
  obtain ⟨a1, a2⟩ := h1.2 0 plan hplan
  obtain ⟨b1, b2⟩ := h2.2 0 plan hplan
  exact ⟨tendsto_nhds_unique a1 b1, tendsto_nhds_unique a2 b2⟩

lemma CS_eq (θ κ Ψ p : ℝ) : longRunCS θ κ Ψ p
    = (θ - p) * (1 - cutoff κ Ψ p) + (1 - cutoff κ Ψ p ^ 2) / 2 := by
  unfold longRunCS
  have : (fun ω : ℝ => θ + ω - p) = fun ω => (θ - p) + ω := by funext ω; ring
  rw [this, intervalIntegral.integral_add intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]
  ring

lemma cutoff_stat (θ δ κ σ : ℝ) (hD : 0 < 4 * δ * σ + (1 - δ) * (3 - 2 * κ)) :
    cutoff κ (PsiF θ δ κ σ) (ppF θ δ κ σ) = ppF θ δ κ σ - θ := by
  have := F2 θ δ κ σ hD
  unfold cutoff; linarith

lemma CS_stat (θ δ κ σ : ℝ) (hD : 0 < 4 * δ * σ + (1 - δ) * (3 - 2 * κ)) :
    longRunCS θ κ (PsiF θ δ κ σ) (ppF θ δ κ σ) = (1 + θ - ppF θ δ κ σ) ^ 2 / 2 := by
  rw [CS_eq, cutoff_stat θ δ κ σ hD]; ring

lemma profit_stat (θ δ κ σ : ℝ) (hD : 0 < 4 * δ * σ + (1 - δ) * (3 - 2 * κ)) :
    longRunProfit κ (PsiF θ δ κ σ) (ppF θ δ κ σ) = ppF θ δ κ σ * (1 + θ - ppF θ δ κ σ) := by
  unfold longRunProfit flowProfit demand
  rw [cutoff_stat θ δ κ σ hD]; ring

lemma hasDeriv_pp (θ δ κ σ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ1 : κ < 1) (hσ0 : 0 < σ) :
    HasDerivAt (ppF θ δ κ) (2 * (θ + 1) * δ * (1 - δ) * (1 - 2 * κ)
      / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2) σ := by
  have hD := D_pos δ κ σ hδ0 hδ1 hκ1 hσ0
  have hN : HasDerivAt (fun s : ℝ => (θ + 1) * ((1 - δ) + 2 * δ * s)) ((θ + 1) * (2 * δ)) σ := by
    have := (((hasDerivAt_id σ).const_mul (2 * δ)).const_add (1 - δ)).const_mul (θ + 1)
    simpa using this
  have hDd : HasDerivAt (fun s : ℝ => 4 * δ * s + (1 - δ) * (3 - 2 * κ)) (4 * δ) σ := by
    have := ((hasDerivAt_id σ).const_mul (4 * δ)).add_const ((1 - δ) * (3 - 2 * κ))
    simpa using this
  have h := hN.div hDd hD.ne'
  refine h.congr_deriv ?_
  beta_reduce
  rw [div_left_inj' (pow_ne_zero 2 hD.ne')]
  ring

lemma hasDeriv_Psi (θ δ κ σ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ1 : κ < 1) (hσ0 : 0 < σ) :
    HasDerivAt (PsiF θ δ κ) ((θ + 1) * δ * (1 - δ) * (1 - 2 * κ) ^ 2
      / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2) σ := by
  have hD := D_pos δ κ σ hδ0 hδ1 hκ1 hσ0
  have hN : HasDerivAt (fun s : ℝ => (θ + 1) * (2 * (1 - δ) * (1 - κ) + δ * s * (3 - 2 * κ)))
      ((θ + 1) * (δ * (3 - 2 * κ))) σ := by
    have := (((hasDerivAt_id σ).const_mul δ).mul_const (3 - 2 * κ)).const_add (2 * (1 - δ) * (1 - κ))
    have := this.const_mul (θ + 1)
    simpa using this
  have hDd : HasDerivAt (fun s : ℝ => 4 * δ * s + (1 - δ) * (3 - 2 * κ)) (4 * δ) σ := by
    have := ((hasDerivAt_id σ).const_mul (4 * δ)).add_const ((1 - δ) * (3 - 2 * κ))
    simpa using this
  have h := hN.div hDd hD.ne'
  refine h.congr_deriv ?_
  beta_reduce
  rw [div_left_inj' (pow_ne_zero 2 hD.ne')]
  ring

lemma q_pos (θ δ κ σ : ℝ) (hθ : -1 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ1 : κ < 1) (hσ0 : 0 < σ) :
    0 < 1 + θ - ppF θ δ κ σ := by
  have hD := D_pos δ κ σ hδ0 hδ1 hκ1 hσ0
  have : 1 + θ - ppF θ δ κ σ = (θ + 1) * (2 * δ * σ + (1 - δ) * (2 - 2 * κ)) / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) := by
    unfold ppF
    obtain ⟨D, hDd⟩ : ∃ D, D = 4 * δ * σ + (1 - δ) * (3 - 2 * κ) := ⟨_, rfl⟩
    rw [← hDd] at hD ⊢
    field_simp
    subst hDd
    ring
  rw [this]
  have h1 : 0 < θ + 1 := by linarith
  have h2 : 0 < (1 - δ) * (2 - 2 * κ) := mul_pos (by linarith) (by linarith)
  positivity

lemma corollary_main (θ δ κ : ℝ) (hθ : -1 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) :
    (∃ Ψf pf : ℝ → ℝ, ∀ σ ∈ admissibleSet κ, IsLongRunOutcome θ δ κ σ (Ψf σ) (pf σ)) ∧
    ∀ Ψf pf : ℝ → ℝ, (∀ σ ∈ admissibleSet κ, IsLongRunOutcome θ δ κ σ (Ψf σ) (pf σ)) →
      (∀ σ ∈ admissibleSet κ,
        (κ < 1 / 2 → ∃ D, HasDerivWithinAt pf D (admissibleSet κ) σ ∧ 0 < D) ∧
        (1 / 2 < κ → ∃ D, HasDerivWithinAt pf D (admissibleSet κ) σ ∧ D < 0) ∧
        (κ < 1 / 2 → ∃ D, HasDerivWithinAt (fun s => longRunCS θ κ (Ψf s) (pf s)) D
          (admissibleSet κ) σ ∧ D < 0) ∧
        (1 / 2 < κ → ∃ D, HasDerivWithinAt (fun s => longRunCS θ κ (Ψf s) (pf s)) D
          (admissibleSet κ) σ ∧ 0 < D) ∧
        (κ ≠ 1 / 2 → ∃ D, HasDerivWithinAt (fun s => longRunProfit κ (Ψf s) (pf s)) D
          (admissibleSet κ) σ ∧ 0 < D) ∧
        (κ ≠ 1 / 2 → ∃ D, HasDerivWithinAt Ψf D (admissibleSet κ) σ ∧ 0 < D)) ∧
      MonotoneOn Ψf (admissibleSet κ) ∧
      (κ ≠ 1 / 2 → StrictMonoOn Ψf (admissibleSet κ)) := by
  refine ⟨⟨PsiF θ δ κ, ppF θ δ κ, fun σ hσ => prop_lr θ δ κ σ hθ hδ0 hδ1 hκ0 hκ1 hσ⟩, ?_⟩
  intro Ψf pf hlr
  have hΨ : ∀ σ ∈ admissibleSet κ, Ψf σ = PsiF θ δ κ σ := fun σ hσ =>
    (lr_unique θ δ κ σ _ _ _ _ (hlr σ hσ) (prop_lr θ δ κ σ hθ hδ0 hδ1 hκ0 hκ1 hσ)).1
  have hp : ∀ σ ∈ admissibleSet κ, pf σ = ppF θ δ κ σ := fun σ hσ =>
    (lr_unique θ δ κ σ _ _ _ _ (hlr σ hσ) (prop_lr θ δ κ σ hθ hδ0 hδ1 hκ0 hκ1 hσ)).2
  have hpos : ∀ σ ∈ admissibleSet κ, 0 < σ := fun σ hσ => hσ.1
  have hk1 : 0 ≤ (1 - 2 * κ) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    have hσ0 := hpos σ hσ
    have hD := D_pos δ κ σ hδ0 hδ1 hκ1 hσ0
    have hD2 : 0 < (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2 := by positivity
    have h1 : 0 < θ + 1 := by linarith
    have hdp := hasDeriv_pp θ δ κ σ hδ0 hδ1 hκ1 hσ0
    have hdΨ := hasDeriv_Psi θ δ κ σ hδ0 hδ1 hκ1 hσ0
    have hq := q_pos θ δ κ σ hθ hδ0 hδ1 hκ1 hσ0
    have hpS : ∀ s ∈ admissibleSet κ, pf s = ppF θ δ κ s := hp
    -- derivative of pf
    have hpf : HasDerivWithinAt pf (2 * (θ + 1) * δ * (1 - δ) * (1 - 2 * κ)
        / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2) (admissibleSet κ) σ :=
      hdp.hasDerivWithinAt.congr hpS (hpS σ hσ)
    have hcsS : ∀ s ∈ admissibleSet κ, longRunCS θ κ (Ψf s) (pf s) = (1 + θ - ppF θ δ κ s) ^ 2 / 2 := by
      intro s hs
      rw [hΨ s hs, hp s hs]
      exact CS_stat θ δ κ s (D_pos δ κ s hδ0 hδ1 hκ1 (hpos s hs))
    have hcs : HasDerivWithinAt (fun s => longRunCS θ κ (Ψf s) (pf s))
        ((1 + θ - ppF θ δ κ σ) * (-(2 * (θ + 1) * δ * (1 - δ) * (1 - 2 * κ)
        / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2))) (admissibleSet κ) σ := by
      have := (((hdp.const_sub (1 + θ)).pow 2).div_const 2).hasDerivWithinAt (s := admissibleSet κ)
      have h2 := this.congr (f := fun s => (1 + θ - ppF θ δ κ s) ^ 2 / 2) hcsS (by rw [hcsS σ hσ])
      refine h2.congr_deriv ?_
      push_cast
      ring
    have hprS : ∀ s ∈ admissibleSet κ, longRunProfit κ (Ψf s) (pf s)
        = ppF θ δ κ s * (1 + θ - ppF θ δ κ s) := by
      intro s hs
      rw [hΨ s hs, hp s hs]
      exact profit_stat θ δ κ s (D_pos δ κ s hδ0 hδ1 hκ1 (hpos s hs))
    have hpr : HasDerivWithinAt (fun s => longRunProfit κ (Ψf s) (pf s))
        (2 * (θ + 1) * δ * (1 - δ) * (1 - 2 * κ) / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2
          * (1 + θ - ppF θ δ κ σ) + ppF θ δ κ σ * (-(2 * (θ + 1) * δ * (1 - δ) * (1 - 2 * κ)
          / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2))) (admissibleSet κ) σ := by
      have := (hdp.mul (hdp.const_sub (1 + θ))).hasDerivWithinAt (s := admissibleSet κ)
      have h2 := this.congr (f := fun s => ppF θ δ κ s * (1 + θ - ppF θ δ κ s)) hprS (by rw [hprS σ hσ])
      exact h2
    have hΨf : HasDerivWithinAt Ψf ((θ + 1) * δ * (1 - δ) * (1 - 2 * κ) ^ 2
        / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2) (admissibleSet κ) σ :=
      hdΨ.hasDerivWithinAt.congr hΨ (hΨ σ hσ)
    have hk' : ∀ x : ℝ, 0 < x → 0 < 2 * (θ + 1) * δ * (1 - δ) * x / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2 := by
      intro x hx
      have := mul_pos (mul_pos (mul_pos h1 hδ0) (sub_pos.mpr hδ1)) hx
      exact div_pos (by nlinarith [this]) hD2
    have hk'' : ∀ x : ℝ, x < 0 → 2 * (θ + 1) * δ * (1 - δ) * x / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2 < 0 := by
      intro x hx
      have := mul_pos (mul_pos (mul_pos h1 hδ0) (sub_pos.mpr hδ1)) (neg_pos.mpr hx)
      exact div_neg_of_neg_of_pos (by nlinarith [this]) hD2
    have hform : 2 * (θ + 1) * δ * (1 - δ) * (1 - 2 * κ) / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2
          * (1 + θ - ppF θ δ κ σ) + ppF θ δ κ σ * (-(2 * (θ + 1) * δ * (1 - δ) * (1 - 2 * κ)
          / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2))
        = 2 * (θ + 1) ^ 2 * δ * (1 - δ) ^ 2 * (1 - 2 * κ) ^ 2
          / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 3 := by
      unfold ppF
      obtain ⟨D, hDd⟩ : ∃ D, D = 4 * δ * σ + (1 - δ) * (3 - 2 * κ) := ⟨_, rfl⟩
      rw [← hDd] at hD ⊢
      have hD' := hD.ne'
      field_simp
      subst hDd
      ring
    have hprpos : κ ≠ 1 / 2 → 0 < 2 * (θ + 1) ^ 2 * δ * (1 - δ) ^ 2 * (1 - 2 * κ) ^ 2
          / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 3 := by
      intro hk
      have hne : 0 < (1 - 2 * κ) ^ 2 := by
        have : 1 - 2 * κ ≠ 0 := fun h => hk (by linarith)
        positivity
      have h3 : 0 < (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 3 := by positivity
      apply div_pos _ h3
      have := mul_pos (mul_pos (mul_pos (mul_pos (pow_pos h1 2) hδ0) (pow_pos (sub_pos.mpr hδ1) 2)) hne) two_pos
      nlinarith [this]
    have hΨpos : κ ≠ 1 / 2 → 0 < (θ + 1) * δ * (1 - δ) * (1 - 2 * κ) ^ 2
        / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 2 := by
      intro hk
      have hne : 0 < (1 - 2 * κ) ^ 2 := by
        have : 1 - 2 * κ ≠ 0 := fun h => hk (by linarith)
        positivity
      apply div_pos _ hD2
      exact mul_pos (mul_pos (mul_pos h1 hδ0) (sub_pos.mpr hδ1)) hne
    have hpr' : HasDerivWithinAt (fun s => longRunProfit κ (Ψf s) (pf s))
        (2 * (θ + 1) ^ 2 * δ * (1 - δ) ^ 2 * (1 - 2 * κ) ^ 2
          / (4 * δ * σ + (1 - δ) * (3 - 2 * κ)) ^ 3) (admissibleSet κ) σ := by
      rw [← hform]; exact hpr
    exact ⟨fun hk => ⟨_, hpf, hk' _ (by linarith)⟩, fun hk => ⟨_, hpf, hk'' _ (by linarith)⟩,
      fun hk => ⟨_, hcs, mul_neg_of_pos_of_neg hq (neg_neg_of_pos (hk' _ (by linarith)))⟩,
      fun hk => ⟨_, hcs, mul_pos hq (neg_pos.mpr (hk'' _ (by linarith)))⟩,
      fun hk => ⟨_, hpr', hprpos hk⟩, fun hk => ⟨_, hΨf, hΨpos hk⟩⟩
  · -- monotone
    have hmono : MonotoneOn (PsiF θ δ κ) (Set.Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      · intro x hx
        exact (hasDeriv_Psi θ δ κ x hδ0 hδ1 hκ1 hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        exact (hasDeriv_Psi θ δ κ x hδ0 hδ1 hκ1 hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hasDeriv_Psi θ δ κ x hδ0 hδ1 hκ1 hx).deriv]
        have h1 : 0 < θ + 1 := by linarith
        positivity
    intro x hx y hy hxy
    rw [hΨ x hx, hΨ y hy]
    exact hmono (hpos x hx) (hpos y hy) hxy
  · intro hk
    have hne : 0 < (1 - 2 * κ) ^ 2 := by
      have : 1 - 2 * κ ≠ 0 := fun h => hk (by linarith)
      positivity
    have hmono : StrictMonoOn (PsiF θ δ κ) (Set.Ioi 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
      · intro x hx
        exact (hasDeriv_Psi θ δ κ x hδ0 hδ1 hκ1 hx).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hasDeriv_Psi θ δ κ x hδ0 hδ1 hκ1 hx).deriv]
        have h1 : 0 < θ + 1 := by linarith
        have hD2 : 0 < (4 * δ * x + (1 - δ) * (3 - 2 * κ)) ^ 2 := by
          have := D_pos δ κ x hδ0 hδ1 hκ1 hx
          positivity
        apply div_pos _ hD2
        exact mul_pos (mul_pos (mul_pos h1 hδ0) (sub_pos.mpr hδ1)) hne
    intro x hx y hy hxy
    rw [hΨ x hx, hΨ y hy]
    exact hmono (hpos x hx) (hpos y hy) hxy

end PricingStars

open PricingStars in
theorem solution (θ δ κ : ℝ) (hθ : -1 < θ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1) :
    (∃ Ψf pf : ℝ → ℝ, ∀ σ ∈ admissibleSet κ, IsLongRunOutcome θ δ κ σ (Ψf σ) (pf σ)) ∧
    ∀ Ψf pf : ℝ → ℝ, (∀ σ ∈ admissibleSet κ, IsLongRunOutcome θ δ κ σ (Ψf σ) (pf σ)) →
      (∀ σ ∈ admissibleSet κ,
        (κ < 1 / 2 → ∃ D, HasDerivWithinAt pf D (admissibleSet κ) σ ∧ 0 < D) ∧
        (1 / 2 < κ → ∃ D, HasDerivWithinAt pf D (admissibleSet κ) σ ∧ D < 0) ∧
        (κ < 1 / 2 → ∃ D, HasDerivWithinAt (fun s => longRunCS θ κ (Ψf s) (pf s)) D
          (admissibleSet κ) σ ∧ D < 0) ∧
        (1 / 2 < κ → ∃ D, HasDerivWithinAt (fun s => longRunCS θ κ (Ψf s) (pf s)) D
          (admissibleSet κ) σ ∧ 0 < D) ∧
        (κ ≠ 1 / 2 → ∃ D, HasDerivWithinAt (fun s => longRunProfit κ (Ψf s) (pf s)) D
          (admissibleSet κ) σ ∧ 0 < D) ∧
        (κ ≠ 1 / 2 → ∃ D, HasDerivWithinAt Ψf D (admissibleSet κ) σ ∧ 0 < D)) ∧
      MonotoneOn Ψf (admissibleSet κ) ∧
      (κ ≠ 1 / 2 → StrictMonoOn Ψf (admissibleSet κ)) :=
  corollary_main θ δ κ hθ hδ0 hδ1 hκ0 hκ1
