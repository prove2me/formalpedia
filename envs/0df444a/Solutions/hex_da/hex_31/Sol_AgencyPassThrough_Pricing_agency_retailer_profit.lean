-- Prove2me | solution 1 for AgencyPassThrough.Pricing.agency_retailer_profit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:02:30.138878+00:00
-- url     : https://prove2.me/submissions/edd64258-489f-4b0e-952b-3867870cb517

import Definitions.hex_21.hex_58.Def_AgencyPassThrough_Pricing_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open AgencyPassThrough.Pricing

set_option autoImplicit false

theorem solution (q : ℝ → ℝ) (D : Set ℝ)
    (hq : DemandStanding q D) (n : ℕ) (cs θB pB : ℝ)
    (hcs : 0 ≤ cs) (hθB0 : 0 ≤ θB)
    (hB : IsAgencyEq q D cs θB pB) :
    piBr n q cs θB pB = (n : ℝ) * lam q pB * q pB *
      (1 + cs * θB * (lam q pB - pB * deriv (lam q) pB) /
        (pB - θB * lam q pB) ^ 2) ∧
    (n : ℝ) * lam q pB * q pB ≤ piBr n q cs θB pB := by
  have hpD : pB ∈ D := hB.1
  have hden : 0 < pB - θB * lam q pB := hB.2.1
  have hden_ne : pB - θB * lam q pB ≠ 0 := ne_of_gt hden
  have hL : 0 < lam q pB := by
    unfold lam
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (hq.q_pos pB hpD)) (hq.A1 pB hpD)
  have hprofit : piBi q cs θB pB =
      cs * θB * lam q pB * q pB / (pB - θB * lam q pB) := by
    unfold piBi alphaB
    field_simp [hden_ne]
    <;> ring
  have hbalance : pB - cs - lam q pB =
      cs * θB * lam q pB *
        (((1 - θB) * lam q pB + pB * (1 - deriv (lam q) pB)) /
          (pB - θB * lam q pB) ^ 2) := by
    linarith [hB.2.2]
  have hdiff : piDot q cs pB - piBi q cs θB pB =
      cs * θB * lam q pB * q pB * (lam q pB - pB * deriv (lam q) pB) /
        (pB - θB * lam q pB) ^ 2 := by
    unfold piDot
    rw [hbalance, hprofit]
    field_simp [hden_ne]
    <;> ring
  have haccount : piBr n q cs θB pB = (n : ℝ) * lam q pB * q pB +
      (n : ℝ) * (piDot q cs pB - piBi q cs θB pB) := by
    unfold piBr piDot piBi
    ring
  constructor
  · rw [haccount, hdiff]
    ring
  · have hA4 : 0 ≤ lam q pB - pB * deriv (lam q) pB := sub_nonneg.mpr (hq.A4 pB hpD)
    have hqpos : 0 < q pB := hq.q_pos pB hpD
    have hdiff_nonneg : 0 ≤ piDot q cs pB - piBi q cs θB pB := by
      rw [hdiff]
      positivity
    rw [haccount]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hdiff_nonneg)
