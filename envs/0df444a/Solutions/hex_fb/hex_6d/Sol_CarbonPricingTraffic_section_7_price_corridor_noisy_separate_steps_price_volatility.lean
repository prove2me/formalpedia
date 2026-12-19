-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_price_volatility
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:24:45.825195+00:00
-- url     : https://prove2.me/submissions/89ba0e60-f5cb-424f-aa60-4df4dc1c7877

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_87.hex_99.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_linear_rate

namespace MNoisyPriceVolC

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

end MNoisyPriceVolC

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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) ≤
      (1 + Real.sqrt (1 - α * κ)) * Real.sqrt (1 - α * κ) ^ k * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        2 * (α * V / (1 - Real.sqrt (1 - α * κ)))) ∧
    (∀ n, ∑ k ∈ Finset.range n, Real.sqrt (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) ≤
      (1 + Real.sqrt (1 - α * κ)) / (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        n * (2 * (α * V / (1 - Real.sqrt (1 - α * κ))))) := by
  have hlr := section_7_price_corridor_noisy_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 obs hstep V hV
  set q := Real.sqrt (1 - α * κ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = 1 - α * κ := Real.sq_sqrt (by linarith)
  set s : ℕ → ℝ := fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) with hs
  have hs0 : 0 ≤ s 0 := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    nlinarith [mul_pos hα hκ0]
  have hV0 : 0 ≤ V := (Real.sqrt_nonneg _).trans (hV 0)
  have hgeo : ∀ n, ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
    intro n
    rw [geom_sum_eq hq1.ne, le_div_iff₀ (by linarith)]
    have : 0 ≤ q ^ n := pow_nonneg hq0 n
    have e : (q ^ n - 1) / (q - 1) * (1 - q) = 1 - q ^ n := by
      have hne : q - 1 ≠ 0 := (show q - 1 < 0 by linarith).ne
      rw [div_mul_eq_mul_div, div_eq_iff hne]
      ring
    rw [e]
    linarith
  set E := α * V / (1 - q) with hE
  have hrate : ∀ n, s n ≤ q ^ n * s 0 + E := by
    intro n
    have h1 := hlr n
    have h2 : α * V * ∑ i ∈ Finset.range n, q ^ i ≤ α * V * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left (hgeo n) (mul_nonneg hα.le hV0)
    have h3 : α * V * (1 / (1 - q)) = E := by rw [hE]; ring
    change s n ≤ _ at h1
    linarith
  have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
    rw [div_pow, Real.sq_sqrt (hw j).le]
  have hstepb : ∀ k, Real.sqrt (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) ≤ (1 + q) * q ^ k * s 0 + 2 * E := by
    intro k
    have ht := MNoisyPriceVolC.sqrt_sum_add_le (fun j => (lam (k + 1) j - ls j) / Real.sqrt (w j))
      (fun j => (ls j - lam k j) / Real.sqrt (w j))
    have e1 : ∑ j, ((lam (k + 1) j - ls j) / Real.sqrt (w j) + (ls j - lam k j) / Real.sqrt (w j)) ^ 2 =
        ∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
    have e2 : ∑ j, ((lam (k + 1) j - ls j) / Real.sqrt (w j)) ^ 2 = ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => (hws j _).symm
    have e3 : ∑ j, ((ls j - lam k j) / Real.sqrt (w j)) ^ 2 = ∑ j, (lam k j - ls j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [← hws j]; ring
    rw [e1, e2, e3] at ht
    have h1 := hrate (k + 1)
    have h2 := hrate k
    have h3 : (1 + q) * q ^ k * s 0 = q ^ (k + 1) * s 0 + q ^ k * s 0 := by ring
    change _ ≤ s (k + 1) + s k at ht
    linarith
  refine ⟨hstepb, fun n => ?_⟩
  have hs0' : 0 ≤ s 0 := hs0
  calc ∑ k ∈ Finset.range n, Real.sqrt (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j)
      ≤ ∑ k ∈ Finset.range n, ((1 + q) * q ^ k * s 0 + 2 * E) :=
        Finset.sum_le_sum fun k _ => hstepb k
    _ = (1 + q) * s 0 * ∑ k ∈ Finset.range n, q ^ k + n * (2 * E) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (1 + q) * s 0 * (1 / (1 - q)) + n * (2 * E) := by
        have := mul_le_mul_of_nonneg_left (hgeo n) (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + q) hs0)
        linarith
    _ = (1 + q) / (1 - q) * s 0 + n * (2 * E) := by ring
