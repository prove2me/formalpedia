-- Prove2me | solution 1 for CatalyticLorenzRE.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:04:05.970045+00:00
-- url     : https://prove2.me/submissions/169bfea5-aa1b-4024-a127-a0acb9973bdf

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

set_option autoImplicit false

open MeasureTheory Set

namespace CatalyticLorenzRE
namespace L13

lemma term_gen (α R p q : ℝ) (hq : 0 < q) (hp : 0 ≤ p) (hpR : p ≤ R * q) (F : ℝ → ℝ)
    (hFc : ContinuousOn F (Icc (p / q) R))
    (hFd : ∀ γ ∈ Ioo (p / q) R, HasDerivAt F (γ ^ (α - 2) * (γ * q - p)) γ) :
    IntervalIntegrable (fun γ => γ ^ (α - 2) * max (γ * q - p) 0) volume 0 R ∧
    ∫ γ in (0:ℝ)..R, γ ^ (α - 2) * max (γ * q - p) 0 = F R - F (p / q) := by
  have hr0 : 0 ≤ p / q := div_nonneg hp hq.le
  have hrR : p / q ≤ R := by rw [div_le_iff₀ hq]; linarith
  have hpq : ∀ γ, p / q ≤ γ → p ≤ γ * q := fun γ h => by
    rwa [div_le_iff₀ hq] at h
  have h1 : IntervalIntegrable (fun γ => γ ^ (α - 2) * (γ * q - p)) volume (p / q) R := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := F)
    · rwa [uIcc_of_le hrR]
    · rw [min_eq_left hrR, max_eq_right hrR]; exact hFd
    · rw [min_eq_left hrR, max_eq_right hrR]
      intro γ hγ
      have : 0 < γ := lt_of_le_of_lt hr0 hγ.1
      have := hpq γ hγ.1.le
      have : 0 ≤ γ ^ (α - 2) := Real.rpow_nonneg (by linarith) _
      positivity
  have heq : ∀ γ ∈ uIcc (p / q) R, γ ^ (α - 2) * max (γ * q - p) 0 = γ ^ (α - 2) * (γ * q - p) := by
    intro γ hγ
    rw [uIcc_of_le hrR] at hγ
    rw [max_eq_left (by linarith [hpq γ hγ.1])]
  have h2 : IntervalIntegrable (fun γ => γ ^ (α - 2) * max (γ * q - p) 0) volume (p / q) R :=
    (intervalIntegrable_congr (fun γ hγ => heq γ (by
      rw [uIcc_of_le hrR]; rw [uIoc_of_le hrR] at hγ; exact ⟨hγ.1.le, hγ.2⟩))).2 h1
  have h0 : ∀ γ ∈ uIcc 0 (p / q), γ ^ (α - 2) * max (γ * q - p) 0 = 0 := by
    intro γ hγ
    rw [uIcc_of_le hr0] at hγ
    have : γ * q ≤ p := by have := hγ.2; rwa [le_div_iff₀ hq] at this
    rw [max_eq_right (by linarith)]; simp
  have h3 : IntervalIntegrable (fun γ => γ ^ (α - 2) * max (γ * q - p) 0) volume 0 (p / q) := by
    have : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 (p / q) := intervalIntegrable_const
    refine this.congr (fun γ hγ => ?_)
    rw [uIoc_of_le hr0] at hγ
    exact (h0 γ (by rw [uIcc_of_le hr0]; exact ⟨hγ.1.le, hγ.2⟩)).symm
  refine ⟨h3.trans h2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h3 h2]
  have e0 : ∫ γ in (0:ℝ)..(p / q), γ ^ (α - 2) * max (γ * q - p) 0 = 0 := by
    rw [intervalIntegral.integral_congr h0]; simp
  have e1 : ∫ γ in (p / q)..R, γ ^ (α - 2) * max (γ * q - p) 0 = F R - F (p / q) := by
    rw [intervalIntegral.integral_congr heq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrR hFc hFd h1
  rw [e0, e1, zero_add]


lemma term_ne (α R p q : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) (hq : 0 < q) (hp : 0 ≤ p)
    (hpR : p ≤ R * q) :
    IntervalIntegrable (fun γ => γ ^ (α - 2) * max (γ * q - p) 0) volume 0 R ∧
    ∫ γ in (0:ℝ)..R, γ ^ (α - 2) * max (γ * q - p) 0 =
      q * (R ^ α / α) - p * (R ^ (α - 1) / (α - 1)) + (1 / (α - 1) - 1 / α) * (q * (p / q) ^ α) := by
  have hα1' : α - 1 ≠ 0 := sub_ne_zero.2 hα1
  have hr0 : 0 ≤ p / q := div_nonneg hp hq.le
  have hrR : p / q ≤ R := by rw [div_le_iff₀ hq]; linarith
  have := term_gen α R p q hq hp hpR (fun γ => q * γ ^ α / α - p * γ ^ (α - 1) / (α - 1)) ?_ ?_
  · refine ⟨this.1, ?_⟩
    rw [this.2]
    have hF : p * (p / q) ^ (α - 1) = q * (p / q) ^ α := by
      rcases hp.eq_or_lt with h | h
      · subst h; simp [Real.zero_rpow hα.ne']
      · have hr : 0 < p / q := div_pos h hq
        rw [Real.rpow_sub_one hr.ne']
        field_simp
    rw [hF]; field_simp; ring
  · rcases hp.eq_or_lt with h | h
    · subst h
      have : ContinuousOn (fun γ : ℝ => q * γ ^ α / α) (Icc (0 / q) R) :=
        ((Real.continuous_rpow_const hα.le).const_smul q |>.div_const α).continuousOn
      simpa using this
    · have hr : 0 < p / q := div_pos h hq
      apply ContinuousOn.sub
      · apply ContinuousOn.div_const
        apply ContinuousOn.mul continuousOn_const
        exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt (by show 0 < x; linarith [hx.1])))
      · apply ContinuousOn.div_const
        apply ContinuousOn.mul continuousOn_const
        exact ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt (by show 0 < x; linarith [hx.1])))
  · intro γ hγ
    have hγ0 : 0 < γ := lt_of_le_of_lt hr0 hγ.1
    have h1 := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hγ0.ne')).const_mul q).div_const α
    have h2 := ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hγ0.ne')).const_mul p).div_const (α - 1)
    refine (h1.sub h2).congr_deriv ?_
    have e1 : γ ^ (α - 1) = γ ^ (α - 2) * γ := by
      rw [← Real.rpow_add_one hγ0.ne']; ring_nf
    have e2 : α - 1 - 1 = α - 2 := by ring
    rw [e2, e1]; field_simp


lemma term_one (R p q : ℝ) (hq : 0 < q) (hp : 0 ≤ p) (hpR : p ≤ R * q) :
    IntervalIntegrable (fun γ => γ ^ ((1:ℝ) - 2) * max (γ * q - p) 0) volume 0 R ∧
    ∫ γ in (0:ℝ)..R, γ ^ ((1:ℝ) - 2) * max (γ * q - p) 0 =
      q * R - p * (Real.log R + 1) + p * Real.log (p / q) := by
  have hr0 : 0 ≤ p / q := div_nonneg hp hq.le
  have := term_gen 1 R p q hq hp hpR (fun γ => q * γ - p * Real.log γ) ?_ ?_
  · refine ⟨this.1, ?_⟩
    rw [this.2]
    have : q * (p / q) = p := by field_simp
    nlinarith [this]
  · rcases hp.eq_or_lt with h | h
    · subst h
      simp only [zero_mul, sub_zero]
      exact (continuous_const.mul continuous_id).continuousOn
    · have hr : 0 < p / q := div_pos h hq
      apply ContinuousOn.sub
      · exact (continuous_const.mul continuous_id).continuousOn
      · apply ContinuousOn.mul continuousOn_const
        exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (by linarith [hx.1]))
  · intro γ hγ
    have hγ0 : 0 < γ := lt_of_le_of_lt hr0 hγ.1
    have h1 : HasDerivAt (fun x : ℝ => q * x) q γ := by simpa using (hasDerivAt_id γ).const_mul q
    have h2 := (Real.hasDerivAt_log hγ0.ne').const_mul p
    refine (h1.sub h2).congr_deriv ?_
    have : γ ^ ((1:ℝ) - 2) = γ⁻¹ := by
      rw [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [this]; field_simp


noncomputable def G (X : CPair) (γ : ℝ) : ℝ := ∑ i, max (γ * X.q i - X.p i) 0

lemma idx_ne (α R : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) (p q : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hpR : p ≤ R * q) (hR : 0 < R) :
    IntervalIntegrable (fun γ => γ ^ (α - 2) * max (γ * q - p) 0) volume 0 R ∧
    ∫ γ in (0:ℝ)..R, γ ^ (α - 2) * max (γ * q - p) 0 =
      q * (R ^ α / α) - p * (R ^ (α - 1) / (α - 1)) + (1 / (α - 1) - 1 / α) * (q * (p / q) ^ α) := by
  rcases hq.eq_or_lt with h | h
  · subst h
    have : p = 0 := by nlinarith
    subst this
    simp only [mul_zero, zero_mul, sub_zero, max_self, zero_div, zero_add, sub_self]
    exact ⟨intervalIntegrable_const, by simp⟩
  · exact term_ne α R p q hα hα1 h hp hpR

lemma idx_one (R : ℝ) (p q : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hpR : p ≤ R * q) (hR : 0 < R) :
    IntervalIntegrable (fun γ => γ ^ ((1:ℝ) - 2) * max (γ * q - p) 0) volume 0 R ∧
    ∫ γ in (0:ℝ)..R, γ ^ ((1:ℝ) - 2) * max (γ * q - p) 0 =
      q * R - p * (Real.log R + 1) + p * Real.log (p / q) := by
  rcases hq.eq_or_lt with h | h
  · subst h
    have : p = 0 := by nlinarith
    subst this
    simp only [mul_zero, zero_mul, sub_zero, max_self, zero_div, zero_add, sub_self]
    exact ⟨intervalIntegrable_const, by simp⟩
  · exact term_one R p q h hp hpR

lemma S_ne (α R : ℝ) (hα : 0 < α) (hα1 : α ≠ 1) (hR : 0 < R) (X : CPair) (hX : X.InLR R) :
    IntervalIntegrable (fun γ => γ ^ (α - 2) * G X γ) volume 0 R ∧
    ∫ γ in (0:ℝ)..R, γ ^ (α - 2) * G X γ =
      R ^ α / α - R ^ (α - 1) / (α - 1) +
        (1 / (α - 1) - 1 / α) * ∑ i, X.q i * (X.p i / X.q i) ^ α := by
  obtain ⟨⟨hp, sp⟩, ⟨hq, sq⟩, hle⟩ := hX
  have hi := fun i => idx_ne α R hα hα1 (X.p i) (X.q i) (hq i) (hp i) (hle i) hR
  have e : (fun γ => γ ^ (α - 2) * G X γ) = fun γ => ∑ i, γ ^ (α - 2) * max (γ * X.q i - X.p i) 0 := by
    funext γ; simp [G, Finset.mul_sum]
  rw [e]
  refine ⟨?_, ?_⟩
  · have := IntervalIntegrable.sum Finset.univ (fun i (_ : i ∈ Finset.univ) => (hi i).1)
    rwa [show (∑ i, fun γ => γ ^ (α - 2) * max (γ * X.q i - X.p i) 0) = fun γ => ∑ i, γ ^ (α - 2) * max (γ * X.q i - X.p i) 0 by funext γ; simp [Finset.sum_apply]] at this
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).1)]
  simp only [fun i => (hi i).2]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, sq, sp]
  ring

lemma S_one (R : ℝ) (hR : 0 < R) (X : CPair) (hX : X.InLR R) :
    IntervalIntegrable (fun γ => γ ^ ((1:ℝ) - 2) * G X γ) volume 0 R ∧
    ∫ γ in (0:ℝ)..R, γ ^ ((1:ℝ) - 2) * G X γ =
      R - (Real.log R + 1) + ∑ i, X.p i * Real.log (X.p i / X.q i) := by
  obtain ⟨⟨hp, sp⟩, ⟨hq, sq⟩, hle⟩ := hX
  have hi := fun i => idx_one R (X.p i) (X.q i) (hq i) (hp i) (hle i) hR
  have e : (fun γ => γ ^ ((1:ℝ) - 2) * G X γ) = fun γ => ∑ i, γ ^ ((1:ℝ) - 2) * max (γ * X.q i - X.p i) 0 := by
    funext γ; simp [G, Finset.mul_sum]
  rw [e]
  refine ⟨?_, ?_⟩
  · have := IntervalIntegrable.sum Finset.univ (fun i (_ : i ∈ Finset.univ) => (hi i).1)
    rwa [show (∑ i, fun γ => γ ^ ((1:ℝ) - 2) * max (γ * X.q i - X.p i) 0) = fun γ => ∑ i, γ ^ ((1:ℝ) - 2) * max (γ * X.q i - X.p i) 0 by funext γ; simp [Finset.sum_apply]] at this
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).1)]
  simp only [fun i => (hi i).2]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sq, sp]
  ring


lemma G_eq (X : CPair) (hX : IsProb X.p ∧ IsProb X.q) (γ : ℝ) :
    G X γ = X.curve γ - 1 + γ := by
  obtain ⟨⟨_, sp⟩, ⟨_, sq⟩⟩ := hX
  have : ∀ i, max (γ * X.q i - X.p i) 0 = max (X.p i - γ * X.q i) 0 - (X.p i - γ * X.q i) := by
    intro i
    rcases le_total (X.p i - γ * X.q i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  simp only [G, CPair.curve, this, Finset.sum_sub_distrib, ← Finset.mul_sum, sp, sq]
  ring

lemma G_bounds (X : CPair) (hX : IsProb X.p ∧ IsProb X.q) (γ : ℝ) (hγ : 0 ≤ γ) :
    0 ≤ G X γ ∧ G X γ ≤ γ := by
  obtain ⟨⟨hp, sp⟩, ⟨hq, sq⟩⟩ := hX
  constructor
  · exact Finset.sum_nonneg (fun i _ => le_max_right _ _)
  · calc G X γ ≤ ∑ i, γ * X.q i := Finset.sum_le_sum (fun i _ =>
          max_le (by linarith [hp i]) (mul_nonneg hγ (hq i)))
      _ = γ := by rw [← Finset.mul_sum, sq, mul_one]

lemma min_rpow (δ γ θ : ℝ) (hδ : 0 < δ) (hγ : 0 < γ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min δ γ ≤ δ ^ θ * γ ^ (1 - θ) := by
  rcases le_total δ γ with h | h
  · rw [min_eq_left h]
    calc δ = δ ^ θ * δ ^ (1 - θ) := by rw [← Real.rpow_add hδ]; simp
      _ ≤ δ ^ θ * γ ^ (1 - θ) := by
        gcongr
  · rw [min_eq_right h]
    calc γ = γ ^ θ * γ ^ (1 - θ) := by rw [← Real.rpow_add hγ]; simp
      _ ≤ δ ^ θ * γ ^ (1 - θ) := by
        gcongr

lemma core (α θ R δ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθα : θ < α) (hR : 0 < R) (hδ : 0 < δ)
    (X Y : CPair) (hX : X.InLR R) (hY : Y.InLR R)
    (hint : IntervalIntegrable (fun γ => γ ^ (α - 2) * G X γ) volume 0 R)
    (hint' : IntervalIntegrable (fun γ => γ ^ (α - 2) * G Y γ) volume 0 R)
    (hc : UnifClose X.curve Y.curve δ) :
    |(∫ γ in (0:ℝ)..R, γ ^ (α - 2) * G X γ) - ∫ γ in (0:ℝ)..R, γ ^ (α - 2) * G Y γ|
      ≤ δ ^ θ * (R ^ (α - θ) / (α - θ)) := by
  rw [← intervalIntegral.integral_sub hint hint']
  have hg : IntervalIntegrable (fun γ : ℝ => δ ^ θ * γ ^ (α - 1 - θ)) volume 0 R :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have := intervalIntegral.norm_integral_le_of_norm_le hR.le
    (f := fun γ => γ ^ (α - 2) * G X γ - γ ^ (α - 2) * G Y γ) (μ := volume)
    (g := fun γ : ℝ => δ ^ θ * γ ^ (α - 1 - θ)) (Filter.Eventually.of_forall (fun t ht => by
      have ht0 : 0 < t := ht.1
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hd : |G X t - G Y t| ≤ min δ t := by
        have hGe := G_eq X ⟨hX.1, hX.2.1⟩ t
        have hGe' := G_eq Y ⟨hY.1, hY.2.1⟩ t
        have b1 := G_bounds X ⟨hX.1, hX.2.1⟩ t ht0.le
        have b2 := G_bounds Y ⟨hY.1, hY.2.1⟩ t ht0.le
        have := hc t ht0.le
        rw [le_min_iff]
        constructor
        · rw [hGe, hGe']
          have h2 : X.curve t - 1 + t - (Y.curve t - 1 + t) = X.curve t - Y.curve t := by ring
          rw [h2]; exact this
        · rw [abs_le]; constructor <;> linarith
      calc t ^ (α - 2) * |G X t - G Y t| ≤ t ^ (α - 2) * (δ ^ θ * t ^ (1 - θ)) := by
            gcongr
            exact hd.trans (min_rpow δ t θ hδ ht0 hθ0.le hθ1)
        _ = δ ^ θ * t ^ (α - 1 - θ) := by
            rw [show α - 1 - θ = (α - 2) + (1 - θ) by ring, Real.rpow_add ht0]; ring)) hg
  refine le_trans (by simpa [Real.norm_eq_abs] using this) (le_of_eq ?_)
  rw [integral_rpow (Or.inl (by linarith))]
  rw [show α - 1 - θ + 1 = α - θ by ring, Real.zero_rpow (by linarith)]
  ring


lemma exists_delta (θ K ε : ℝ) (hθ : 0 < θ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ^ θ * K ≤ ε := by
  refine ⟨(ε / (K + 1)) ^ (1 / θ), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

lemma log_lip (a b m : ℝ) (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hb0 : 0 < b := lt_of_lt_of_le hm hb
  have key : ∀ a b : ℝ, 0 < b → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m → True := fun _ _ _ _ _ => trivial
  have h1 : ∀ a b : ℝ, 0 < a → 0 < b → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b ha hb hmb
    have : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at this
    refine this.trans ?_
    have : a / b - 1 = (a - b) / b := by field_simp
    rw [this]
    calc (a - b) / b ≤ |a - b| / b := by gcongr; exact le_abs_self _
      _ ≤ |a - b| / m := by gcongr
  rw [abs_le]
  constructor
  · have := h1 b a hb0 ha0 ha
    rw [abs_sub_comm] at this; linarith
  · exact (h1 a b ha0 hb0 hb)

lemma Q_ite (α R : ℝ) (X : CPair) (hX : X.InLR R) :
    (∑ x, if 0 < X.q x then X.p x ^ α * X.q x ^ (1 - α) else 0) = ∑ i, X.q i * (X.p i / X.q i) ^ α := by
  obtain ⟨⟨hp, _⟩, ⟨hq, _⟩, hle⟩ := hX
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with h
  · rw [Real.div_rpow (hp i) h.le, Real.rpow_sub h, Real.rpow_one]
    field_simp
  · have : X.q i = 0 := le_antisymm (not_lt.1 h) (hq i)
    simp [this]

lemma Q_lower_lt (α R : ℝ) (hα : 0 < α) (hα1 : α < 1) (hR : 1 ≤ R) (X : CPair) (hX : X.InLR R) :
    R ^ (α - 1) ≤ ∑ i, X.q i * (X.p i / X.q i) ^ α := by
  have hX' := hX
  obtain ⟨⟨hp, sp⟩, ⟨hq, sq⟩, hle⟩ := hX
  calc R ^ (α - 1) = ∑ i, R ^ (α - 1) * X.p i := by rw [← Finset.mul_sum, sp, mul_one]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      rcases (hq i).eq_or_lt with h | h
      · have : X.p i = 0 := by have := hle i; rw [← h] at this; linarith [hp i]
        simp [← h, this]
      · have hr : 0 ≤ X.p i / X.q i := div_nonneg (hp i) h.le
        have hrR : X.p i / X.q i ≤ R := by rw [div_le_iff₀ h]; linarith [hle i]
        rcases hr.eq_or_lt with h0 | h0
        · have : X.p i = 0 := by
            rw [eq_comm, div_eq_zero_iff] at h0; rcases h0 with h0 | h0
            · exact h0
            · linarith
          simp [this, Real.zero_rpow hα.ne']
        · have hp0 : X.p i ≠ 0 := by
            intro h'; rw [h', zero_div] at h0; exact lt_irrefl _ h0
          have e : (X.p i / X.q i) ^ α = (X.p i / X.q i) * (X.p i / X.q i) ^ (α - 1) := by
            rw [Real.rpow_sub_one h0.ne']; field_simp
          have h3 : R ^ (α - 1) ≤ (X.p i / X.q i) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos h0 hrR (by linarith)
          rw [e]
          have : X.q i * (X.p i / X.q i) = X.p i := by field_simp
          calc R ^ (α - 1) * X.p i = X.q i * (X.p i / X.q i) * R ^ (α - 1) := by rw [this]; ring
            _ ≤ X.q i * ((X.p i / X.q i) * (X.p i / X.q i) ^ (α - 1)) := by
              rw [mul_assoc]; gcongr)

lemma Q_lower_gt (α R : ℝ) (hα : 1 < α) (X : CPair) (hX : X.InLR R) :
    1 ≤ ∑ i, X.q i * (X.p i / X.q i) ^ α := by
  obtain ⟨⟨hp, sp⟩, ⟨hq, sq⟩, hle⟩ := hX
  calc (1:ℝ) = ∑ i, (X.q i + α * (X.p i - X.q i)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, sp, sq]; ring
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      rcases (hq i).eq_or_lt with h | h
      · have : X.p i = 0 := by have := hle i; rw [← h] at this; linarith [hp i]
        simp [← h, this]
      · have hr : 0 ≤ X.p i / X.q i := div_nonneg (hp i) h.le
        have := one_add_mul_self_le_rpow_one_add (s := X.p i / X.q i - 1) (by linarith) hα.le
        simp only [add_sub_cancel] at this
        have e : X.q i + α * (X.p i - X.q i) = X.q i * (1 + α * (X.p i / X.q i - 1)) := by
          field_simp
        rw [e]; gcongr)


lemma cont_pos (α : ℝ) (hα : 0 < α) : LorenzCont (renyiCl α) := by
  intro R hR ε hε
  have hR0 : 0 < R := by linarith
  set θ : ℝ := min α 1 / 2 with hθ
  have hmin : 0 < min α 1 := lt_min hα one_pos
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [min_le_right α 1]
  have hθα : θ < α := by rw [hθ]; linarith [min_le_left α 1]
  set C : ℝ := R ^ (α - θ) / (α - θ) with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; have : 0 < α - θ := by linarith
    positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h1 : α = 1
  · subst h1
    obtain ⟨δ, hδ, hδε⟩ := exists_delta θ (C / Real.log 2) ε hθ0 (by positivity) hε
    refine ⟨δ, hδ, fun X Y hX hY hc => ?_⟩
    have hK : ∀ Z : CPair, renyiCl 1 Z = (∑ i, Z.p i * Real.log (Z.p i / Z.q i)) / Real.log 2 := by
      intro Z
      simp [renyiCl, klCl, Real.logb, Finset.sum_div, mul_div_assoc]
    have sX := S_one R hR0 X hX
    have sY := S_one R hR0 Y hY
    have := core 1 θ R δ hθ0 hθ1 hθα hR0 hδ X Y hX hY sX.1 sY.1 hc
    rw [sX.2, sY.2] at this
    rw [hK X, hK Y, ← sub_div, abs_div, abs_of_pos hl2, div_le_iff₀ hl2]
    calc |(∑ i, X.p i * Real.log (X.p i / X.q i)) - ∑ i, Y.p i * Real.log (Y.p i / Y.q i)|
        = |R - (Real.log R + 1) + ∑ i, X.p i * Real.log (X.p i / X.q i) -
            (R - (Real.log R + 1) + ∑ i, Y.p i * Real.log (Y.p i / Y.q i))| := by
          congr 1; ring
      _ ≤ δ ^ θ * C := this
      _ = δ ^ θ * (C / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ ε * Real.log 2 := by gcongr
  · have hα1' : α - 1 ≠ 0 := sub_ne_zero.2 h1
    set k : ℝ := 1 / (α - 1) - 1 / α with hk
    have hk0 : k ≠ 0 := by
      rw [hk]; intro h; field_simp at h; apply hα1'; linarith
    set m : ℝ := min 1 (R ^ (α - 1)) with hm
    have hm0 : 0 < m := lt_min one_pos (Real.rpow_pos_of_pos hR0 _)
    have hQ : ∀ Z : CPair, Z.InLR R → m ≤ ∑ i, Z.q i * (Z.p i / Z.q i) ^ α := by
      intro Z hZ
      rcases lt_or_gt_of_ne h1 with h | h
      · exact (min_le_right _ _).trans (Q_lower_lt α R hα h hR Z hZ)
      · exact (min_le_left _ _).trans (Q_lower_gt α R h Z hZ)
    set K0 : ℝ := C / (|k| * m * |α - 1| * Real.log 2) with hK0
    have hK00 : 0 ≤ K0 := by
      rw [hK0]; have := abs_pos.2 hk0; have := abs_pos.2 hα1'; positivity
    obtain ⟨δ, hδ, hδε⟩ := exists_delta θ K0 ε hθ0 hK00 hε
    refine ⟨δ, hδ, fun X Y hX hY hc => ?_⟩
    have hD : ∀ Z : CPair, Z.InLR R → renyiCl α Z =
        (α - 1)⁻¹ * (Real.log (∑ i, Z.q i * (Z.p i / Z.q i) ^ α) / Real.log 2) := by
      intro Z hZ
      simp only [renyiCl, if_neg h1, Real.logb, Q_ite α R Z hZ]
    have sX := S_ne α R hα h1 hR0 X hX
    have sY := S_ne α R hα h1 hR0 Y hY
    have hcore := core α θ R δ hθ0 hθ1 hθα hR0 hδ X Y hX hY sX.1 sY.1 hc
    rw [sX.2, sY.2] at hcore
    set QX := ∑ i, X.q i * (X.p i / X.q i) ^ α with hQX
    set QY := ∑ i, Y.q i * (Y.p i / Y.q i) ^ α with hQY
    have h2 : |k| * |QX - QY| ≤ δ ^ θ * C := by
      rw [← abs_mul]
      refine le_trans (le_of_eq ?_) hcore
      congr 1; ring
    have h3 := log_lip QX QY m hm0 (hQ X hX) (hQ Y hY)
    have hka := abs_pos.2 hk0
    have hαa := abs_pos.2 hα1'
    rw [hD X hX, hD Y hY, ← mul_sub, ← sub_div, abs_mul, abs_div, abs_inv, abs_of_pos hl2]
    have h4 : |QX - QY| ≤ δ ^ θ * C / |k| := by rw [le_div_iff₀ hka]; linarith
    calc |α - 1|⁻¹ * (|Real.log QX - Real.log QY| / Real.log 2)
        ≤ |α - 1|⁻¹ * ((|QX - QY| / m) / Real.log 2) := by gcongr
      _ ≤ |α - 1|⁻¹ * (((δ ^ θ * C / |k|) / m) / Real.log 2) := by gcongr
      _ = δ ^ θ * K0 := by rw [hK0]; field_simp
      _ ≤ ε := hδε


lemma not_dmin : ¬ LorenzCont dminCl := by
  intro h
  obtain ⟨δ, hδ, H⟩ := h 2 (by norm_num) (1 / 2) (by norm_num)
  set η : ℝ := min δ (1 / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by norm_num)
  have hηδ : η ≤ δ := min_le_left _ _
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  let X : CPair := ⟨2, ![1, 0], ![1 / 2, 1 / 2]⟩
  let Y : CPair := ⟨2, ![1 - η, η], ![1 / 2, 1 / 2]⟩
  have hX : X.InLR 2 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [X]
    · simp [X, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [X]
    · simp [X, Fin.sum_univ_two]; norm_num
    · intro i; fin_cases i <;> simp [X]
  have hY : Y.InLR 2 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [Y] <;> linarith
    · simp [Y, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [Y]
    · simp [Y, Fin.sum_univ_two]; norm_num
    · intro i; fin_cases i <;> simp [Y] <;> linarith
  have hc : UnifClose X.curve Y.curve δ := by
    intro γ hγ
    simp only [CPair.curve, X, Y, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have a1 : max (1 - γ * (1 / 2)) 0 ≤ max (1 - η - γ * (1 / 2)) 0 + η :=
      max_le (by linarith [le_max_left (1 - η - γ * (1 / 2)) (0:ℝ)])
        (by linarith [le_max_right (1 - η - γ * (1 / 2)) (0:ℝ)])
    have a2 : max (1 - η - γ * (1 / 2)) 0 ≤ max (1 - γ * (1 / 2)) 0 :=
      max_le_max (by linarith) le_rfl
    have a3 : max (η - γ * (1 / 2)) 0 ≤ η := max_le (by linarith) hη0.le
    have a4 : 0 ≤ max (η - γ * (1 / 2)) 0 := le_max_right _ _
    have a5 : max (0 - γ * (1 / 2)) 0 = 0 := max_eq_right (by linarith)
    rw [abs_le]; constructor <;> linarith
  have := H X Y hX hY hc
  have e1 : dminCl X = 1 := by
    simp [dminCl, X, Fin.sum_univ_two]
  have e2 : dminCl Y = 0 := by
    have hlt : η < 1 := by linarith
    simp [dminCl, Y, Fin.sum_univ_two, hlt, hη0]
    norm_num
  rw [e1, e2] at this
  norm_num at this


lemma not_dmax : ¬ LorenzCont dmaxCl := by
  intro h
  obtain ⟨δ, hδ, H⟩ := h 2 (by norm_num) (1 / 2) (by norm_num)
  set η : ℝ := min δ 1 with hη
  have hη0 : 0 < η := lt_min hδ one_pos
  have hηδ : η ≤ δ := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  let X : CPair := ⟨2, ![η / 2, 1 - η / 2], ![η / 2, 1 - η / 2]⟩
  let Y : CPair := ⟨2, ![η, 1 - η], ![η / 2, 1 - η / 2]⟩
  have hX : X.InLR 2 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [X] <;> linarith
    · simp [X, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [X] <;> linarith
    · simp [X, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [X] <;> linarith
  have hY : Y.InLR 2 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [Y] <;> linarith
    · simp [Y, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [Y] <;> linarith
    · simp [Y, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [Y] <;> linarith
  have hc : UnifClose X.curve Y.curve δ := by
    intro γ hγ
    simp only [CPair.curve, X, Y, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have b1 := abs_max_sub_max_le_abs (η / 2 - γ * (η / 2)) (η - γ * (η / 2)) 0
    have b2 := abs_max_sub_max_le_abs (1 - η / 2 - γ * (1 - η / 2)) (1 - η - γ * (1 - η / 2)) 0
    have c1 : |η / 2 - γ * (η / 2) - (η - γ * (η / 2))| = η / 2 := by
      rw [show η / 2 - γ * (η / 2) - (η - γ * (η / 2)) = -(η / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
    have c2 : |1 - η / 2 - γ * (1 - η / 2) - (1 - η - γ * (1 - η / 2))| = η / 2 := by
      rw [show 1 - η / 2 - γ * (1 - η / 2) - (1 - η - γ * (1 - η / 2)) = η / 2 by ring,
        abs_of_pos (by linarith)]
    rw [c1] at b1; rw [c2] at b2
    rw [abs_le] at b1 b2 ⊢; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have := H X Y hX hY hc
  have hqpos : ∀ x : Fin 2, 0 < ![η / 2, 1 - η / 2] x := by
    intro x; fin_cases x <;> simp <;> linarith
  have e1 : dmaxCl X = 0 := by
    unfold dmaxCl
    have : (fun x : {x : Fin X.n // 0 < X.q x} => X.p x / X.q x) = fun _ => 1 := by
      funext x
      have : X.p x = X.q x := by
        obtain ⟨x, _⟩ := x; rfl
      rw [this, div_self (ne_of_gt x.2)]
    rw [this]
    have : Nonempty {x : Fin X.n // 0 < X.q x} := ⟨⟨0, hqpos 0⟩⟩
    rw [ciSup_const]; simp
  have e2 : dmaxCl Y = 1 := by
    unfold dmaxCl
    have hs : (⨆ x : {x : Fin Y.n // 0 < Y.q x}, Y.p x / Y.q x) = 2 := by
      have : Nonempty {x : Fin Y.n // 0 < Y.q x} := ⟨⟨0, hqpos 0⟩⟩
      apply le_antisymm
      · apply ciSup_le
        intro x
        rw [div_le_iff₀ x.2]
        exact hY.2.2 x.1
      · refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, hqpos 0⟩ ?_
        show (2:ℝ) ≤ η / (η / 2)
        rw [le_div_iff₀ (by linarith)]; linarith
    rw [hs]; simp
  rw [e1, e2] at this
  norm_num at this

end L13

theorem main13 :
    (∀ α : ℝ, 0 < α → LorenzCont (renyiCl α)) ∧ ¬ LorenzCont dminCl ∧ ¬ LorenzCont dmaxCl :=
  ⟨L13.cont_pos, L13.not_dmin, L13.not_dmax⟩

end CatalyticLorenzRE

theorem solution :
    (∀ α : ℝ, 0 < α → CatalyticLorenzRE.LorenzCont (CatalyticLorenzRE.renyiCl α)) ∧
      ¬ CatalyticLorenzRE.LorenzCont CatalyticLorenzRE.dminCl ∧
      ¬ CatalyticLorenzRE.LorenzCont CatalyticLorenzRE.dmaxCl :=
  CatalyticLorenzRE.main13
