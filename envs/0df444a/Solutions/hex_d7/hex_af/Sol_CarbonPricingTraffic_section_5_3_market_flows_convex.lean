-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_flows_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:14:57.411926+00:00
-- url     : https://prove2.me/submissions/53084735-1b86-4ea9-a061-4d378080337e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_1e.hex_7a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_optimal

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ)
    (hg0 : ∀ ip, 0 ≤ g0 ip) (B : ℝ) (hB : 0 ≤ B) :
    Convex ℝ {x | ∃ t, N.IsMarketEquilibrium τ g0 B x t} ∧
      ∀ x y, (∃ t, N.IsMarketEquilibrium τ g0 B x t) →
        (∃ t, N.IsMarketEquilibrium τ g0 B y t) → Φ x = Φ y := by
  have hiff := section_5_3_market_equilibrium_iff_optimal N τ Φ hΦ g0 hg0 B hB
  refine ⟨fun x hx y hy a b ha hb hab => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨hxF, hxB, hxo⟩ := (hiff x).1 hx
    obtain ⟨hyF, hyB, hyo⟩ := (hiff y).1 hy
    have hΦxy : Φ x = Φ y := le_antisymm (hxo y hyF hyB) (hyo x hxF hxB)
    set z := a • x + b • y with hz
    have hzF : z ∈ N.feasible := by
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := hxF.1 ip; have := hyF.1 ip; positivity
      · simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hxF.2 i, hyF.2 i]
        rw [← add_mul, hab, one_mul]
    have hzG : N.G1 g0 z = a * N.G1 g0 x + b * N.G1 g0 y := by
      simp only [hz, Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    have hzB : N.G1 g0 z ≤ B := by
      rw [hzG]
      have := mul_le_mul_of_nonneg_left hxB ha
      have := mul_le_mul_of_nonneg_left hyB hb
      nlinarith
    have hconv := hΦ.2.2 (x := x) (y := y) (fun ip => hxF.1 ip) (fun ip => hyF.1 ip) ha hb hab
    simp only [smul_eq_mul] at hconv
    refine (hiff z).2 ⟨hzF, hzB, fun w hw hwB => ?_⟩
    have := hxo w hw hwB
    have : a * Φ x + b * Φ y = Φ x := by rw [← hΦxy]; rw [← add_mul, hab, one_mul]
    linarith
  · obtain ⟨hxF, hxB, hxo⟩ := (hiff x).1 hx
    obtain ⟨hyF, hyB, hyo⟩ := (hiff y).1 hy
    exact le_antisymm (hxo y hyF hyB) (hyo x hxF hxB)
