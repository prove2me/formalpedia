-- Prove2me | solution 1 for MarketplaceScalability.hasDerivAt_ratio
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:12:30.665313+00:00
-- url     : https://prove2.me/submissions/8e567529-dec4-41bf-820d-5dfe86b794a4

import Mathlib
import Definitions.hex_0c.hex_5a.Def_MarketplaceScalability_Model
import Definitions.hex_91.hex_f0.Def_MarketplaceScalability_Params_pi

open MarketplaceScalability Filter Topology

namespace MSRatio

lemma one_sub_pos (M : Model) : 0 < 1 - M.α := by linarith [M.alpha_lt_one]

lemma D_anti (M : Model) : StrictAntiOn M.D M.J := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 M.qbar)
  · intro x hx
    exact (M.differentiableAt_D x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    exact M.deriv_D_neg x hx

/-- The image of `J` under `(1 - α) D` is a neighbourhood of each of its points. -/
lemma image_mem_nhds (M : Model) {x : ℝ} (hx : x ∈ M.J) :
    (fun y => (1 - M.α) * M.D y) '' M.J ∈ 𝓝 ((1 - M.α) * M.D x) := by
  set g := fun y => (1 - M.α) * M.D y with hg
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  rw [hJ] at hx
  obtain ⟨a, ha0, hax⟩ := exists_between hx.1
  obtain ⟨b, hxb, hbq⟩ := exists_between hx.2
  have haJ : a ∈ M.J := ⟨ha0, hax.trans hx.2⟩
  have hbJ : b ∈ M.J := ⟨hx.1.trans hxb, hbq⟩
  have hxJ : x ∈ M.J := hx
  have hga : g x < g a := by
    have := D_anti M haJ hxJ hax
    simp only [hg]; nlinarith [one_sub_pos M]
  have hgb : g b < g x := by
    have := D_anti M hxJ hbJ hxb
    simp only [hg]; nlinarith [one_sub_pos M]
  have hcont : ContinuousOn g (Set.Icc a b) := by
    intro y hy
    have hyJ : y ∈ M.J := ⟨ha0.trans_le hy.1, hy.2.trans_lt hbq⟩
    exact ((M.differentiableAt_D y hyJ).continuousAt.const_mul _).continuousWithinAt
  have hsub : Set.Ioo (g b) (g a) ⊆ g '' M.J := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ :=
      intermediate_value_Icc' (hax.trans hxb).le hcont (Set.Ioo_subset_Icc_self hy)
    exact ⟨z, ⟨ha0.trans_le hz.1, hz.2.trans_lt hbq⟩, hzy⟩
  exact Filter.mem_of_superset (Ioo_mem_nhds hgb hga) hsub

lemma q_spec (M : Model) {r : ℝ} (hr : r ∈ (fun y => (1 - M.α) * M.D y) '' M.J) :
    M.q r ∈ M.J ∧ (1 - M.α) * M.D (M.q r) = r := by
  obtain ⟨x, hxJ, hx⟩ := hr
  have hex : ∃ a ∈ M.J, (fun y => (1 - M.α) * M.D y) a = r := ⟨x, hxJ, hx⟩
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

/-- `q` is continuous at every point of the image. -/
lemma q_continuousAt (M : Model) {r : ℝ} (hr : r ∈ (fun y => (1 - M.α) * M.D y) '' M.J) :
    ContinuousAt M.q r := by
  set g := fun y => (1 - M.α) * M.D y with hg
  obtain ⟨hqJ, hqr⟩ := q_spec M hr
  have hJ : M.J = Set.Ioo 0 M.qbar := rfl
  have hnhds := image_mem_nhds M hqJ
  have hgq : g (M.q r) = r := hqr
  rw [hqr] at hnhds
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hqJ' : M.q r ∈ Set.Ioo 0 M.qbar := hqJ
  -- pick points a < q r < b inside J within ε
  set a := max (M.q r - ε / 2) (M.q r / 2) with ha
  set b := min (M.q r + ε / 2) ((M.q r + M.qbar) / 2) with hb
  have haJ : a ∈ M.J := by
    rw [hJ]; constructor
    · exact lt_of_lt_of_le (by linarith [hqJ'.1]) (le_max_right _ _)
    · exact max_lt (by linarith [hqJ'.2]) (by linarith [hqJ'.1, hqJ'.2])
  have hbJ : b ∈ M.J := by
    rw [hJ]; constructor
    · exact lt_min (by linarith [hqJ'.1]) (by linarith [hqJ'.1, hqJ'.2])
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hqJ'.2])
  have hax : a < M.q r := max_lt (by linarith) (by linarith [hqJ'.1])
  have hxb : M.q r < b := lt_min (by linarith) (by linarith [hqJ'.2])
  have hga : r < g a := by
    have := D_anti M haJ hqJ hax
    rw [← hgq]; simp only [hg]; nlinarith [one_sub_pos M]
  have hgb : g b < r := by
    have := D_anti M hqJ hbJ hxb
    rw [← hgq]; simp only [hg]; nlinarith [one_sub_pos M]
  obtain ⟨δ0, hδ0, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨min δ0 (min (g a - r) (r - g b)), lt_min hδ0 (lt_min (by linarith) (by linarith)), ?_⟩
  intro s hs
  have hs0 : dist s r < δ0 := lt_of_lt_of_le hs (min_le_left _ _)
  have hs1 : |s - r| < min (g a - r) (r - g b) :=
    lt_of_lt_of_le hs (min_le_right _ _)
  rw [abs_lt] at hs1
  have hs1a := lt_of_lt_of_le hs1.2 (min_le_left _ _)
  have hs1b : -(r - g b) < s - r := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs1.1
  obtain ⟨hqsJ, hqs⟩ := q_spec M (hball hs0)
  have hgs : g (M.q s) = s := hqs
  have h1 : a < M.q s := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := D_anti M hqsJ haJ h
      have : g a < g (M.q s) := by simp only [hg]; nlinarith [one_sub_pos M]
      linarith
    · rw [h] at hgs; linarith
  have h2 : M.q s < b := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have := D_anti M hbJ hqsJ h
      have : g (M.q s) < g b := by simp only [hg]; nlinarith [one_sub_pos M]
      linarith
    · rw [← h] at hgs; linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : M.q r - ε / 2 ≤ a := le_max_left _ _
    linarith
  · have : b ≤ M.q r + ε / 2 := min_le_left _ _
    linarith

lemma q_hasDerivAt (M : Model) {r : ℝ} (hr : r ∈ (fun y => (1 - M.α) * M.D y) '' M.J) :
    HasDerivAt M.q (1 / ((1 - M.α) * deriv M.D (M.q r))) r := by
  obtain ⟨hqJ, hqr⟩ := q_spec M hr
  have hf : HasDerivAt (fun y => (1 - M.α) * M.D y) ((1 - M.α) * deriv M.D (M.q r)) (M.q r) :=
    (M.differentiableAt_D _ hqJ).hasDerivAt.const_mul _
  have hne : (1 - M.α) * deriv M.D (M.q r) ≠ 0 :=
    mul_ne_zero (one_sub_pos M).ne' (M.deriv_D_neg _ hqJ).ne
  have hev : ∀ᶠ y in 𝓝 r, (fun y => (1 - M.α) * M.D y) (M.q y) = y := by
    obtain ⟨x, hxJ, hx⟩ := hr
    have := image_mem_nhds M hxJ
    rw [show (1 - M.α) * M.D x = r from hx] at this
    filter_upwards [this] with y hy using (q_spec M hy).2
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse (q_continuousAt M hr) hf hne hev

end MSRatio

open MSRatio

theorem solution (M : Model) {p : ℝ} (hp : p ∈ Set.Ioc 0 M.cbar) :
    HasDerivAt (fun r => deriv M.pi r / deriv M.q r)
      (1 + 1 / (1 - M.α) + (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p) p ∧
    0 < 1 + 1 / (1 - M.α) + (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p := by
  set S := (fun y => (1 - M.α) * M.D y) '' M.J with hS
  have hpS : p ∈ S := by
    obtain ⟨x, hxJ, hx⟩ := M.range_foc p hp
    exact ⟨x, hxJ, hx⟩
  have ha := one_sub_pos M
  have hSn : S ∈ 𝓝 p := by
    obtain ⟨x, hxJ, hx⟩ := hpS
    have := image_mem_nhds M hxJ
    rwa [show (1 - M.α) * M.D x = p from hx] at this
  obtain ⟨hqpJ, hqp⟩ := q_spec M hpS
  -- the derivative of q and of π at every point of S
  have hderq : ∀ r ∈ S, deriv M.q r = 1 / ((1 - M.α) * deriv M.D (M.q r)) :=
    fun r hr => (q_hasDerivAt M hr).deriv
  have hpi : ∀ r ∈ S, HasDerivAt M.pi
      (M.α * (M.D (M.q r) * deriv M.q r) + (1 * M.q r + (r - M.c) * deriv M.q r)) r := by
    intro r hr
    obtain ⟨hqJ, -⟩ := q_spec M hr
    have hq := q_hasDerivAt M hr
    rw [← hq.deriv] at hq
    have hR : HasDerivAt (fun y => M.R (M.q y)) (M.D (M.q r) * deriv M.q r) r :=
      (M.hasDerivAt_R _ hqJ).comp r hq
    have h := (hR.const_mul M.α).add (((hasDerivAt_id r).sub_const M.c).mul hq)
    exact h
  -- near p the ratio has a closed form
  set h : ℝ → ℝ := fun r =>
    M.α * M.D (M.q r) + (1 - M.α) * M.q r * deriv M.D (M.q r) + r - M.c with hh
  have heq : (fun r => deriv M.pi r / deriv M.q r) =ᶠ[𝓝 p] h := by
    filter_upwards [hSn] with r hr
    obtain ⟨hqJ, -⟩ := q_spec M hr
    rw [(hpi r hr).deriv, hderq r hr]
    have hD := (M.deriv_D_neg _ hqJ).ne
    simp only [hh]
    field_simp
    ring
  -- derivative of the closed form
  obtain ⟨hqJ, -⟩ := q_spec M hpS
  have hq := q_hasDerivAt M hpS
  rw [← hq.deriv] at hq
  have hD : HasDerivAt (fun r => M.D (M.q r)) (deriv M.D (M.q p) * deriv M.q p) p :=
    (M.differentiableAt_D _ hqJ).hasDerivAt.comp p hq
  have hD' : HasDerivAt (fun r => deriv M.D (M.q r))
      (deriv (deriv M.D) (M.q p) * deriv M.q p) p :=
    (M.differentiableAt_deriv_D _ hqJ).hasDerivAt.comp p hq
  have hhd := ((((hD.const_mul M.α).add ((hq.const_mul (1 - M.α)).mul hD')).add
    (hasDerivAt_id p)).sub_const M.c)
  have hqd : deriv M.q p = 1 / ((1 - M.α) * deriv M.D (M.q p)) := hderq p hpS
  have hDn := (M.deriv_D_neg _ hqJ).ne
  have hval : M.α * (deriv M.D (M.q p) * deriv M.q p) +
      ((1 - M.α) * deriv M.q p * deriv M.D (M.q p) +
        (1 - M.α) * M.q p * (deriv (deriv M.D) (M.q p) * deriv M.q p)) + 1 =
      1 + 1 / (1 - M.α) + (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p := by
    rw [hqd]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have := hhd.congr_of_eventuallyEq heq
    rw [← hval]
    convert this using 1
  · have hqneg : deriv M.q p < 0 := by
      rw [hqd]
      exact div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg ha (M.deriv_D_neg _ hqJ))
    have hq0 : 0 < M.q p := hqJ.1
    have h2 := M.deriv2_D_nonpos _ hqJ
    have : 0 ≤ (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p * deriv M.q p := by
      have h3 : (1 - M.α) * deriv (deriv M.D) (M.q p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le h2
      have h4 : (1 - M.α) * deriv (deriv M.D) (M.q p) * M.q p ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h3 hq0.le
      exact mul_nonneg_of_nonpos_of_nonpos h4 hqneg.le
    have : 0 < 1 / (1 - M.α) := by positivity
    linarith
