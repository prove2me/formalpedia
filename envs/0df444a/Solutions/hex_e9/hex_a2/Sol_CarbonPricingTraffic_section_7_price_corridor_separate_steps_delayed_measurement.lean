-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_delayed_measurement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:55:26.740789+00:00
-- url     : https://prove2.me/submissions/0ae019b3-a7f3-4c35-9273-ce14f412ec97

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5b.hex_f2.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_time_varying_error_bound
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

namespace MDelayC

theorem sqrt_sum_add_le {J : Type} [Fintype J] (f h : J → ℝ) :
    Real.sqrt (∑ j, (f j + h j) ^ 2) ≤ Real.sqrt (∑ j, f j ^ 2) + Real.sqrt (∑ j, h j ^ 2) := by
  have hF : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ j, f j * h j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, h j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfh : ∑ j, f j * h j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, h j ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j, (f j + h j) ^ 2 = ∑ j, f j ^ 2 + 2 * ∑ j, f j * h j + ∑ j, h j ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hH
  nlinarith

end MDelayC

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam (k - 1))) - B j))))
    (q β ρ : ℝ) (hq : q = Real.sqrt (1 - α * κ))
    (hβ : β = α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ)
    (hρ : ρ = (q + β + Real.sqrt ((q + β) ^ 2 + 4 * β)) / 2) :
    (∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      ρ ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j)) ∧
    (q + 2 * β < 1 → ρ < 1 ∧
      Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0)) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  obtain ⟨hone, -⟩ :=
    section_7_price_corridor_noisy_separate_steps_time_varying_error_bound N τ μ hμ
      hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0
      (fun k j => Inst.totalExt (Inst.constExt g) j (xs (lam (k - 1)))) hstep
  set Cw := ∑ j, w j * ∑ ip, g j ip ^ 2 with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le
    (Finset.sum_nonneg fun ip _ => sq_nonneg _)
  set s : ℕ → ℝ := fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) with hs
  have hs0 : ∀ n, 0 ≤ s n := fun n => Real.sqrt_nonneg _
  -- emissions are Lipschitz in the flow
  have hG : ∀ x y : N.Flow,
      Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j x -
        Inst.totalExt (Inst.constExt g) j y) ^ 2) ≤
        Real.sqrt Cw * Real.sqrt (∑ ip, (x ip - y ip) ^ 2) := by
    intro x y
    rw [← Real.sqrt_mul hCw0]
    apply Real.sqrt_le_sqrt
    have hdiff : ∀ j, Inst.totalExt (Inst.constExt g) j x - Inst.totalExt (Inst.constExt g) j y =
        ∑ ip, g j ip * (x ip - y ip) := by
      intro j
      simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
    calc ∑ j, w j * (Inst.totalExt (Inst.constExt g) j x - Inst.totalExt (Inst.constExt g) j y) ^ 2
        ≤ ∑ j, w j * ((∑ ip, g j ip ^ 2) * ∑ ip, (x ip - y ip) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j).le
          rw [hdiff j]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = Cw * ∑ ip, (x ip - y ip) ^ 2 := by
          rw [hCw, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
  -- equilibrium flows are Lipschitz in the price
  have hX : ∀ l l' : J → ℝ, (∀ j, 0 ≤ l j) → (∀ j, 0 ≤ l' j) →
      μ * Real.sqrt (∑ ip, (xs l ip - xs l' ip) ^ 2) ≤
        Real.sqrt Cw * Real.sqrt (∑ j, (l j - l' j) ^ 2 / w j) := by
    intro l l' hl hl'
    have hL := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g l' l (xs l') (xs l)
      (hxs l' hl') (hxs l hl)).2
    have hcs' : ∀ ip, (∑ j, (l j - l' j) * g j ip) ^ 2 ≤
        (∑ j, (l j - l' j) ^ 2 / w j) * (∑ j, w j * g j ip ^ 2) := by
      intro ip
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => (l j - l' j) / Real.sqrt (w j)) (fun j => Real.sqrt (w j) * g j ip)
      have e1 : ∀ j, (l j - l' j) / Real.sqrt (w j) * (Real.sqrt (w j) * g j ip) =
          (l j - l' j) * g j ip := fun j => by
        have := Real.sqrt_pos.mpr (hw j)
        field_simp
      have e2 : ∀ j, ((l j - l' j) / Real.sqrt (w j)) ^ 2 = (l j - l' j) ^ 2 / w j :=
        fun j => by rw [div_pow, Real.sq_sqrt (hw j).le]
      have e3 : ∀ j, (Real.sqrt (w j) * g j ip) ^ 2 = w j * g j ip ^ 2 :=
        fun j => by rw [mul_pow, Real.sq_sqrt (hw j).le]
      simp only [e1, e2, e3] at h
      exact h
    have hsumip : ∑ ip, (∑ j, (l j - l' j) * g j ip) ^ 2 ≤ (∑ j, (l j - l' j) ^ 2 / w j) * Cw := by
      calc ∑ ip, (∑ j, (l j - l' j) * g j ip) ^ 2
          ≤ ∑ ip, (∑ j, (l j - l' j) ^ 2 / w j) * (∑ j, w j * g j ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => hcs' ip
        _ = (∑ j, (l j - l' j) ^ 2 / w j) * Cw := by
            rw [← Finset.mul_sum, hCw, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [← Real.sqrt_mul hCw0, mul_comm Cw]
    rw [show μ * Real.sqrt (∑ ip, (xs l ip - xs l' ip) ^ 2) =
        Real.sqrt (μ ^ 2 * ∑ ip, (xs l ip - xs l' ip) ^ 2) by
      rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]]
    exact Real.sqrt_le_sqrt (hL.trans hsumip)
  -- triangle inequality for the weighted price norm
  have htri : ∀ k, Real.sqrt (∑ j, (lam k j - lam (k + 1) j) ^ 2 / w j) ≤ s k + s (k + 1) := by
    intro k
    have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
      rw [div_pow, Real.sq_sqrt (hw j).le]
    have h := MDelayC.sqrt_sum_add_le (fun j => (lam k j - ls j) / Real.sqrt (w j))
      (fun j => (ls j - lam (k + 1) j) / Real.sqrt (w j))
    have e1 : ∑ j, ((lam k j - ls j) / Real.sqrt (w j) + (ls j - lam (k + 1) j) / Real.sqrt (w j)) ^ 2 =
        ∑ j, (lam k j - lam (k + 1) j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
    have e2 : ∑ j, ((ls j - lam (k + 1) j) / Real.sqrt (w j)) ^ 2 =
        ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [← hws j]; ring_nf
    have e3 : ∑ j, ((lam k j - ls j) / Real.sqrt (w j)) ^ 2 = ∑ j, (lam k j - ls j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [← hws j]
    rw [e1, e2, e3] at h
    exact h
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  -- the delayed error
  have hdel : ∀ k, α * Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
      Inst.totalExt (Inst.constExt g) j (xs (lam (k + 1)))) ^ 2) ≤ β * (s k + s (k + 1)) := by
    intro k
    have h1 := hG (xs (lam k)) (xs (lam (k + 1)))
    have h2 := hX (lam k) (lam (k + 1)) (hnn k) (hnn (k + 1))
    have h3 := htri k
    have hsq : Real.sqrt Cw * Real.sqrt Cw = Cw := Real.mul_self_sqrt hCw0
    have h4 : μ * Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
        Inst.totalExt (Inst.constExt g) j (xs (lam (k + 1)))) ^ 2) ≤ Cw * (s k + s (k + 1)) := by
      calc μ * Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
            Inst.totalExt (Inst.constExt g) j (xs (lam (k + 1)))) ^ 2)
          ≤ μ * (Real.sqrt Cw * Real.sqrt (∑ ip, (xs (lam k) ip - xs (lam (k + 1)) ip) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hμ.le
        _ = Real.sqrt Cw * (μ * Real.sqrt (∑ ip, (xs (lam k) ip - xs (lam (k + 1)) ip) ^ 2)) := by
            ring
        _ ≤ Real.sqrt Cw * (Real.sqrt Cw *
              Real.sqrt (∑ j, (lam k j - lam (k + 1) j) ^ 2 / w j)) :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt Cw * (Real.sqrt Cw * (s k + s (k + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
        _ = Cw * (s k + s (k + 1)) := by rw [← mul_assoc, hsq]
    rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hμ]
    nlinarith
  -- recursion
  have hrec1 : s 1 ≤ q * s 0 := by
    have h := hone 0
    simp only [Nat.zero_sub, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Finset.sum_const_zero, Real.sqrt_zero, add_zero] at h
    rw [hq]
    exact h
  have hrec : ∀ k, s (k + 2) ≤ (q + β) * s (k + 1) + β * s k := by
    intro k
    have h := hone (k + 1)
    have hd := hdel k
    simp only [Nat.add_sub_cancel] at h
    rw [← hq] at h
    change s (k + 1 + 1) ≤ q * s (k + 1) + _ at h
    nlinarith
  -- the root ρ
  have hD : 0 ≤ (q + β) ^ 2 + 4 * β := by positivity
  have hsqD : Real.sqrt ((q + β) ^ 2 + 4 * β) ^ 2 = (q + β) ^ 2 + 4 * β := Real.sq_sqrt hD
  have hsqge : q + β ≤ Real.sqrt ((q + β) ^ 2 + 4 * β) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hρq : q ≤ ρ := by rw [hρ]; linarith
  have hρ0 : 0 ≤ ρ := le_trans hq0 hρq
  have hρeq : (q + β) * ρ + β = ρ ^ 2 := by rw [hρ]; nlinarith
  have hbound : ∀ n, s n ≤ ρ ^ n * s 0 ∧ s (n + 1) ≤ ρ ^ (n + 1) * s 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [zero_add, pow_one]
      exact hrec1.trans (mul_le_mul_of_nonneg_right hρq (hs0 0))
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec n
      have h1 : (q + β) * s (n + 1) ≤ (q + β) * (ρ ^ (n + 1) * s 0) :=
        mul_le_mul_of_nonneg_left ih.2 (by linarith)
      have h2 : β * s n ≤ β * (ρ ^ n * s 0) := mul_le_mul_of_nonneg_left ih.1 hβ0
      have e : (q + β) * (ρ ^ (n + 1) * s 0) + β * (ρ ^ n * s 0) = ρ ^ (n + 1 + 1) * s 0 := by
        have hp : ρ ^ (n + 1 + 1) = ρ ^ n * ((q + β) * ρ + β) := by rw [hρeq]; ring
        rw [hp]; ring
      linarith
  refine ⟨fun n => (hbound n).1, fun hlt => ?_⟩
  have hρ1 : ρ < 1 := by
    have h2 : Real.sqrt ((q + β) ^ 2 + 4 * β) < 2 - q - β := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    rw [hρ]; linarith
  refine ⟨hρ1, ?_⟩
  have hA : Filter.Tendsto (fun n : ℕ => ρ ^ n * s 0) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (s 0)
    simpa using this
  exact squeeze_zero hs0 (fun n => (hbound n).1) hA
