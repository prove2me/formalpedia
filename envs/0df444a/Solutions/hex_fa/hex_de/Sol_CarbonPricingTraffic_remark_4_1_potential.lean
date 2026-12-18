-- Prove2me | solution 1 for CarbonPricingTraffic.remark_4_1_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:03:58.841783+00:00
-- url     : https://prove2.me/submissions/5dca9a8e-d7a5-43a6-8957-5bcade9c2083

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_7c.hex_7e.Thm_CarbonPricingTraffic_lemma_4_1_potential_monotone

namespace CarbonPricingTraffic.R41P

open Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le

/-- A nonnegative combination of convex potentials is a convex potential of the combination. -/
theorem pot_sum (N : Inst) {J : Type} [Fintype J] (g : J → N.Flow → N.Flow)
    (Ψ : J → N.Flow → ℝ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    IsConvexPotential N.feasible (fun x => ∑ j, w j * Ψ j x)
      (fun x ip => ∑ j, w j * g j x ip) := by
  have hd : ∀ j, DifferentiableOn ℝ (Ψ j) (Ici 0) := fun j => (hΨ j).1.1
  refine ⟨⟨?_, fun x hx a => ?_⟩, ?_⟩
  · exact DifferentiableOn.fun_sum fun j _ => (hd j).const_mul (w j)
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => ∑ j, w j * Ψ j x)
        (∑ j, w j • fderivWithin ℝ (Ψ j) (Ici 0) x) (Ici 0) x :=
      HasFDerivWithinAt.fun_sum fun j _ => ((hd j x hx0).hasFDerivWithinAt.const_mul (w j))
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.smul_apply, (hΨ j).1.2 x hx a, smul_eq_mul]
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have : ∀ j, w j * Ψ j (a • x + b • y) ≤ a * (w j * Ψ j x) + b * (w j * Ψ j y) := by
      intro j
      have := (hΨ j).2.2 hx hy ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left this (hw j)]
    calc ∑ j, w j * Ψ j (a • x + b • y)
        ≤ ∑ j, (a * (w j * Ψ j x) + b * (w j * Ψ j y)) := Finset.sum_le_sum fun j _ => this j
      _ = a • ∑ j, w j * Ψ j x + b • ∑ j, w j * Ψ j y := by
        simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]

end CarbonPricingTraffic.R41P

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g : J → N.Flow → N.Flow)
    (Ψ : J → N.Flow → ℝ) (hΨ : ∀ j, IsConvexPotential N.feasible (Ψ j) (g j))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα : α₁ < α₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ g (α₁ • w)) (hx₂ : x₂ ∈ N.WE τ g (α₂ • w)) :
    ∑ j, w j * Ψ j x₂ ≤ ∑ j, w j * Ψ j x₁ ∧ Φ x₁ ≤ Φ x₂ := by
  have hpot := R41P.pot_sum N g Ψ hΨ w hw
  have hWE : ∀ α : ℝ, N.WE τ g (α • w) =
      N.WE τ (fun (_ : Unit) => fun x ip => ∑ j, w j * g j x ip) (fun _ => α) := by
    intro α
    have hc : Inst.pricedCost τ g (α • w) =
        Inst.pricedCost τ (fun (_ : Unit) => fun x ip => ∑ j, w j * g j x ip) (fun _ => α) := by
      funext x ip
      simp only [Inst.pricedCost, Pi.smul_apply, smul_eq_mul, Fintype.univ_unit,
        Finset.sum_singleton, Finset.mul_sum, mul_assoc]
    simp only [Inst.WE, hc]
  rw [hWE] at hx₁ hx₂
  exact lemma_4_1_potential_monotone N τ Φ hΦ _ _ hpot α₁ α₂ hα₁ hα x₁ x₂ hx₁ hx₂
