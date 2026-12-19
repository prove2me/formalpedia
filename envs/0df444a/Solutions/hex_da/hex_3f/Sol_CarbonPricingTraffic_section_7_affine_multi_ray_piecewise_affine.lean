-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_multi_ray_piecewise_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:45:51.275946+00:00
-- url     : https://prove2.me/submissions/f5b7c0e0-6eb9-4e13-97ab-316ba9374e12

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_32.hex_e4.Thm_CarbonPricingTraffic_section_7_affine_curve_breakpoint_bound

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ)
    (g : J → N.Path → ℝ) (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q)
    (l0 d : J → ℝ) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow,
      (∀ (s : ℝ) (y : N.Flow), y ∈ N.WE τ (Inst.constExt g) (fun j => l0 j + s * d j) ↔ y = xf s) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ IsContPiecewiseAffine xf n := by
  intro τ
  set b' : N.Path → ℝ := fun p => b p + ∑ j, l0 j * g j p with hb'
  set g' : N.Path → ℝ := fun p => ∑ j, d j * g j p with hg'
  obtain ⟨xf, hu, n, hn, hcpa⟩ := section_7_affine_curve_breakpoint_bound N A b' g' hA
  refine ⟨xf, fun s y => ?_, n, hn, hcpa⟩
  have hcost : Inst.pricedCost τ (Inst.constExt g) (fun j => l0 j + s * d j) =
      Inst.pricedCost (fun x p => ∑ q, A p q * x q + b' p) (N.single g') (fun _ => s) := by
    funext x ip
    simp only [Inst.pricedCost, Inst.constExt, Inst.single, τ, hb', hg', Finset.univ_unique,
      Finset.sum_singleton, Finset.mul_sum]
    have : ∑ j, (l0 j + s * d j) * g j ip = ∑ j, l0 j * g j ip + ∑ j, s * (d j * g j ip) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [this]
    ring
  have : y ∈ N.WE τ (Inst.constExt g) (fun j => l0 j + s * d j) ↔
      y ∈ N.WE1 (fun x p => ∑ q, A p q * x q + b' p) g' s := by
    show N.IsWardrop _ y ↔ N.IsWardrop _ y
    rw [hcost]
  rw [this]
  exact hu s y
