-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_polynomial_strict_implementability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:56:11.433253+00:00
-- url     : https://prove2.me/submissions/131699cf-af95-4d09-b42f-0363f7d6ed05

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_ea.hex_7a.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_sandwich
import Theorems.hex_f6.hex_0d.Thm_CarbonPricingTraffic_corollary_4_3_strict_implementability

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e)
    (B : ℝ) (hB : 0 ≤ B) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : Inst.totalExt (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () y < B) :
    (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t →
      (N.WE τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t)).Nonempty ∧
        ∀ x ∈ N.WE τ (fun (_ : Unit) => fun x k =>
            ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t),
          Inst.totalExt (fun (_ : Unit) => fun x k =>
            ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x ≤ (d + 1) * B) ∧
      N.StrictlyImplementable τ (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => (d + 1) * B) := by
  obtain ⟨⟨⟨hdiff, hgrad⟩, hconv⟩, hsand⟩ :=
    corollary_4_3_polynomial_sandwich δ hδ K d hK a ha
  have hsub : N.feasible ⊆ Set.Ici (0 : N.Flow) := fun z hz => (fun ip => hz.1 ip : (0 : N.Flow) ≤ z)
  have hpot : IsConvexPotential N.feasible
      (fun x : N.Flow => ∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1))
      (fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) :=
    ⟨⟨hdiff, fun x hx => hgrad x (hsub hx)⟩, hconv⟩
  exact corollary_4_3_strict_implementability N τ Φ hΦ _ _ hpot d hd
    (fun x hx => hsand x (hsub hx)) B hB y hy hyB
