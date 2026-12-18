-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_polynomial_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:51:07.469146+00:00
-- url     : https://prove2.me/submissions/6ab79121-1615-4e1c-b107-2b099be23745

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_b5.hex_48.Thm_CarbonPricingTraffic_proposition_4_2_monomial

namespace CarbonPricingTraffic.PolySand

open Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le

/-- A finite sum of convex potentials on the orthant is a convex potential of the sum. -/
theorem pot_finset_sum {ι κs : Type} [Fintype ι] (S : Set (ι → ℝ)) (hS : S ⊆ Ici 0)
    (K : Finset κs) (Ψ : κs → (ι → ℝ) → ℝ) (g : κs → (ι → ℝ) → ι → ℝ)
    (h : ∀ κ ∈ K, IsConvexPotential S (Ψ κ) (g κ)) :
    IsConvexPotential S (fun x => ∑ κ ∈ K, Ψ κ x) (fun x k => ∑ κ ∈ K, g κ x k) := by
  refine ⟨⟨DifferentiableOn.fun_sum fun κ hκ => (h κ hκ).1.1, fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : ι → ℝ) := hS hx
    have h1 : HasFDerivWithinAt (fun x => ∑ κ ∈ K, Ψ κ x)
        (∑ κ ∈ K, fderivWithin ℝ (Ψ κ) (Ici 0) x) (Ici 0) x :=
      HasFDerivWithinAt.fun_sum fun κ hκ => ((h κ hκ).1.1 x hx0).hasFDerivWithinAt
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun κ hκ => (h κ hκ).1.2 x hx a
  · refine ⟨convex_Ici 0, fun x hx y hy s t hs ht hst => ?_⟩
    calc ∑ κ ∈ K, Ψ κ (s • x + t • y) ≤ ∑ κ ∈ K, (s • Ψ κ x + t • Ψ κ y) :=
          Finset.sum_le_sum fun κ hκ => (h κ hκ).2.2 hx hy hs ht hst
      _ = s • ∑ κ ∈ K, Ψ κ x + t • ∑ κ ∈ K, Ψ κ y := by
          simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]

end CarbonPricingTraffic.PolySand

open CarbonPricingTraffic in
theorem solution {ι E : Type} [Fintype ι] [Fintype E] (δ : E → ι → ℝ)
    (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d)
    (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e) :
    IsConvexPotential (Set.Ici 0)
        (fun x : ι → ℝ => ∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1))
        (fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) ∧
      ∀ x ∈ Set.Ici (0 : ι → ℝ),
        (∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1) ≤
          ∑ k, (∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) * x k) ∧
        ∑ k, (∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) * x k ≤
          (d + 1) * ∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1) := by
  have hmon := fun κ (hκ : κ ∈ K) => proposition_4_2_monomial δ hδ (a κ) (ha κ) κ (hK κ hκ).1
  refine ⟨PolySand.pot_finset_sum (Set.Ici 0) le_rfl K _ _ fun κ hκ => (hmon κ hκ).1, ?_⟩
  intro x hx
  set ℓ : E → ℝ := fun e => ∑ k, δ e k * x k with hℓ
  have hℓnn : ∀ e, 0 ≤ ℓ e := fun e =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hδ e k) (hx k)
  -- `G(x) = ∑_κ ∑_e a_{κ,e} ℓ_e^{κ+1}`
  have hG : ∑ k, (∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) * x k =
      ∑ κ ∈ K, ∑ e, a κ e * ℓ e ^ (κ + 1) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hp : ℓ e ^ (κ + 1) = ℓ e ^ κ * ℓ e := by
      rw [Real.rpow_add_one' (hℓnn e) (by linarith [(hK κ hκ).1])]
    rw [hp]
    simp only [hℓ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hG]
  constructor
  · refine Finset.sum_le_sum fun κ hκ => Finset.sum_le_sum fun e _ => ?_
    have hκ1 : (1 : ℝ) ≤ κ + 1 := by linarith [(hK κ hκ).1]
    have hpow : 0 ≤ a κ e * ℓ e ^ (κ + 1) := mul_nonneg (ha κ e) (Real.rpow_nonneg (hℓnn e) _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun κ hκ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hκ0 : (0 : ℝ) < κ + 1 := by linarith [(hK κ hκ).1]
    have hpow : 0 ≤ a κ e * ℓ e ^ (κ + 1) := mul_nonneg (ha κ e) (Real.rpow_nonneg (hℓnn e) _)
    have e1 : (d + 1) * (a κ e / (κ + 1) * ℓ e ^ (κ + 1)) =
        (d + 1) / (κ + 1) * (a κ e * ℓ e ^ (κ + 1)) := by field_simp
    rw [e1]
    have : 1 ≤ (d + 1) / (κ + 1) := by rw [le_div_iff₀ hκ0]; linarith [(hK κ hκ).2]
    nlinarith
