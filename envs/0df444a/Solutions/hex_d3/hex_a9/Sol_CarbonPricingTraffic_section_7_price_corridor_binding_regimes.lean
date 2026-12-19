-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_binding_regimes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:49:15.676552+00:00
-- url     : https://prove2.me/submissions/5451c484-efb0-42bc-b0db-f625bd90f80a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error
import Theorems.hex_c4.hex_b3.Thm_CarbonPricingTraffic_section_7_price_corridor_emission_formula

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B lo hi : ℝ) (xlo xhi : N.Flow)
    (hxlo : xlo ∈ N.WE1 τ g lo) (hxhi : xhi ∈ N.WE1 τ g hi)
    (l : ℝ) (x : N.Flow) (hl : lo ≤ l ∧ l ≤ hi) (hx : x ∈ N.WE1 τ g l)
    (hup : lo < l → B ≤ N.G1 g x) (hdown : l < hi → N.G1 g x ≤ B) :
    (B < N.G1 g xhi → l = hi ∧ B < N.G1 g x) ∧
    (N.G1 g xlo < B → l = lo ∧ N.G1 g x < B) ∧
    (N.G1 g xhi ≤ B → B ≤ N.G1 g xlo → N.G1 g x = B) := by
  have R := fun (s t : ℝ) (y z : N.Flow) (hy : y ∈ N.WE1 τ g s) (hz : z ∈ N.WE1 τ g t) =>
    section_7_robust_price_implementation_error N τ μ hμ hsm g s t y z hy hz
  have h1 : N.G1 g x ≤ N.G1 g xlo := (R lo l xlo x hxlo hx).2.1 hl.1
  have h2 : N.G1 g xhi ≤ N.G1 g x := (R l hi x xhi hx hxhi).2.1 hl.2
  have e := section_7_price_corridor_emission_formula N τ μ hμ hsm g B lo hi xlo xhi hxlo hxhi
    l x hl hx hup hdown
  refine ⟨fun hB => ?_, fun hB => ?_, fun hB1 hB2 => ?_⟩
  · have hl' : l = hi := by
      by_contra hne
      have := hdown (lt_of_le_of_ne hl.2 hne)
      linarith
    exact ⟨hl', by linarith⟩
  · have hl' : l = lo := by
      by_contra hne
      have := hup (lt_of_le_of_ne hl.1 (Ne.symm hne))
      linarith
    exact ⟨hl', by linarith⟩
  · rw [e, max_eq_right hB1, min_eq_right hB2]
