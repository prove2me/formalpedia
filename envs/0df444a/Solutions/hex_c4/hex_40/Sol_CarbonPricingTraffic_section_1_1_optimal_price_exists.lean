-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_1_optimal_price_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:25:24.20273+00:00
-- url     : https://prove2.me/submissions/f9e4628d-71de-41aa-bf02-698ae72a0eb0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_fe.hex_a8.Thm_CarbonPricingTraffic_section_6_2_emission_curve_continuous

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ)
    (F : ℝ → ℝ → ℝ) (hF : Continuous fun q : ℝ × ℝ => F q.1 q.2) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    ∃ l₀ ∈ Set.Icc 0 Λ, (N.WE1 τ g0 l₀).Nonempty ∧
      ∀ x₀ ∈ N.WE1 τ g0 l₀, ∀ l ∈ Set.Icc 0 Λ, ∀ x ∈ N.WE1 τ g0 l,
        F (T x₀) (N.G1 g0 x₀) ≤ F (T x) (N.G1 g0 x) := by
  intro load τ g0 T
  obtain ⟨Γ, Θ, hΓ, hΘ, -, hcurve⟩ :=
    CarbonPricingTraffic.section_6_2_emission_curve_continuous N uses t hcont hmono ge
  have hh : Continuous fun l : ℝ => F (Θ l) (Γ l) :=
    hF.comp (hΘ.prodMk hΓ)
  obtain ⟨l₀, hl₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Λ)).exists_isMinOn
    (Set.nonempty_Icc.2 hΛ) hh.continuousOn
  refine ⟨l₀, hl₀, (hcurve l₀).1, fun x₀ hx₀ l hl x hx => ?_⟩
  obtain ⟨a1, a2⟩ := (hcurve l₀).2 x₀ hx₀
  obtain ⟨b1, b2⟩ := (hcurve l).2 x hx
  have h1 : T x₀ = Θ l₀ := a2
  have h2 : T x = Θ l := b2
  rw [h1, h2, a1, b1]
  exact hmin hl
