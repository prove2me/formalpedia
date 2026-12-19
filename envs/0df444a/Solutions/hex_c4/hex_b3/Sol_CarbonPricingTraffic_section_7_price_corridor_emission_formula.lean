-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_emission_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:43:18.99693+00:00
-- url     : https://prove2.me/submissions/71e154c4-00db-409d-8167-a93a6cce4d84

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B lo hi : ℝ) (xlo xhi : N.Flow)
    (hxlo : xlo ∈ N.WE1 τ g lo) (hxhi : xhi ∈ N.WE1 τ g hi)
    (l : ℝ) (x : N.Flow) (hl : lo ≤ l ∧ l ≤ hi) (hx : x ∈ N.WE1 τ g l)
    (hup : lo < l → B ≤ N.G1 g x) (hdown : l < hi → N.G1 g x ≤ B) :
    N.G1 g x = min (N.G1 g xlo) (max (N.G1 g xhi) B) := by
  have R := fun (s t : ℝ) (y z : N.Flow) (hy : y ∈ N.WE1 τ g s) (hz : z ∈ N.WE1 τ g t) =>
    section_7_robust_price_implementation_error N τ μ hμ hsm g s t y z hy hz
  -- emissions are antitone in the price
  have h1 : N.G1 g x ≤ N.G1 g xlo := (R lo l xlo x hxlo hx).2.1 hl.1
  have h2 : N.G1 g xhi ≤ N.G1 g x := (R l hi x xhi hx hxhi).2.1 hl.2
  -- equal prices give equal emissions
  have heq : ∀ (t : ℝ) (y z : N.Flow), y ∈ N.WE1 τ g t → z ∈ N.WE1 τ g t →
      N.G1 g y = N.G1 g z := by
    intro t y z hy hz
    exact le_antisymm ((R t t z y hz hy).2.1 le_rfl) ((R t t y z hy hz).2.1 le_rfl)
  rcases lt_or_eq_of_le hl.1 with hlo | hlo
  · rcases lt_or_eq_of_le hl.2 with hhi | hhi
    · -- interior: G = B
      have hB : N.G1 g x = B := le_antisymm (hdown hhi) (hup hlo)
      rw [hB, max_eq_right (hB ▸ h2), min_eq_right (hB ▸ h1)]
    · -- at the ceiling: G ≥ B and G = G(xhi)
      subst hhi
      have hE : N.G1 g x = N.G1 g xhi := heq l x xhi hx hxhi
      have hB := hup hlo
      rw [← hE, max_eq_left hB, min_eq_right h1]
  · subst hlo
    have hE : N.G1 g x = N.G1 g xlo := heq lo x xlo hx hxlo
    rcases lt_or_eq_of_le hl.2 with hhi | hhi
    · -- at the floor: G ≤ B
      have hB := hdown hhi
      rw [← hE]
      exact (min_eq_left (le_max_of_le_right (b := N.G1 g xhi) hB)).symm
    · -- lo = l = hi
      subst hhi
      have hE2 : N.G1 g x = N.G1 g xhi := heq lo x xhi hx hxhi
      rw [← hE, ← hE2, max_comm]
      exact (min_eq_left (le_max_right _ _)).symm
