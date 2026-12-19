-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_containing_market_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:26:25.20976+00:00
-- url     : https://prove2.me/submissions/c28e00aa-7b4d-412e-a461-38ecd9e4471d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_6b.hex_93.Thm_CarbonPricingTraffic_section_7_price_corridor_equilibrium_flow_unique

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (Inst.totalExt (Inst.constExt g) j xstar - B j) = 0)
    (hin : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (l : J → ℝ) (x : N.Flow) (hl : ∀ j, lo j ≤ l j ∧ l j ≤ hi j)
    (hx : x ∈ N.WE τ (Inst.constExt g) l)
    (hup : ∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x)
    (hdown : ∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j) :
    x = xstar ∧ (∀ j, Inst.totalExt (Inst.constExt g) j x ≤ B j) ∧
      ∀ j, (l j - lo j) * (Inst.totalExt (Inst.constExt g) j x - B j) = 0 := by
  -- the market equilibrium is a corridor equilibrium for [lo, hi]
  have hupS : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar := by
    intro j hj
    rcases mul_eq_zero.mp (hcs j) with h | h
    · linarith [hlo j]
    · linarith
  have hdownS : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j :=
    fun j _ => hB j
  obtain ⟨hxx, -⟩ := section_7_price_corridor_equilibrium_flow_unique N τ μ hμ hsm g B
    lo hi l ls x xstar hl hin hx hxstar hup hdown hupS hdownS
  subst hxx
  refine ⟨rfl, hB, fun j => ?_⟩
  rcases (hl j).1.lt_or_eq with h | h
  · have := hup j h
    have := hB j
    have : Inst.totalExt (Inst.constExt g) j x - B j = 0 := by linarith
    rw [this, mul_zero]
  · rw [← h, sub_self, zero_mul]
