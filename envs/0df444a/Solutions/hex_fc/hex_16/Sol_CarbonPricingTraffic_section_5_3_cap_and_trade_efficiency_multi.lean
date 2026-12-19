-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_cap_and_trade_efficiency_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:46:40.494407+00:00
-- url     : https://prove2.me/submissions/c28db965-c146-4539-b265-48c6ed66b78c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_9b.hex_7d.Thm_CarbonPricingTraffic_section_7_cost_effective_abatement_multi

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (α β : ℝ) (hs : IsSmooth N τ α β) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (price : J → ℝ) (hp : ∀ j, 0 ≤ price j) (x : N.Flow)
    (hx : x ∈ N.WE τ (Inst.constExt g0) price)
    (hslack : ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0)
    (y : N.Flow) (hy : y ∈ N.feasible) (hyB : N.Respects (Inst.constExt g0) B y) :
    ∑ ip, τ x ip * x ip ≤ α / (1 - β) * ∑ ip, τ y ip * y ip := by
  have hβ1 : β < 1 := hs.2.2.1
  have h := (section_7_cost_effective_abatement_multi N τ α β hs g0 price x hx y hy).1
  have h2 : ∑ j, price j * (Inst.totalExt (Inst.constExt g0) j y -
      Inst.totalExt (Inst.constExt g0) j x) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    have e : price j * (Inst.totalExt (Inst.constExt g0) j y - Inst.totalExt (Inst.constExt g0) j x) =
        price j * (Inst.totalExt (Inst.constExt g0) j y - B j) := by
      linear_combination (-1 : ℝ) * hslack j
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (hp j) (by linarith [hyB j])
  have h1b : 0 < 1 - β := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1b]
  nlinarith
