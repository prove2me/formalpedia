-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_min_revenue_system_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:02:28.312781+00:00
-- url     : https://prove2.me/submissions/9b418181-7985-4063-84ae-9602cbdbbfae

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a9.hex_98.Thm_CarbonPricingTraffic_section_1_2_toll_polyhedron
import Theorems.hex_ac.hex_36.Thm_CarbonPricingTraffic_section_1_2_min_revenue_tolls

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (ht' : ∀ e z, 0 ≤ z → 0 ≤ t' e z) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    ∀ xs ∈ N.feasible, (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
      ∃ θs : E → ℝ, ((∀ e, 0 ≤ θs e) ∧
          N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θs e) xs) ∧
        (∀ θ : E → ℝ, (∀ e, 0 ≤ θ e) →
          N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) xs →
          ∑ e, load xs e * θs e ≤ ∑ e, load xs e * θ e) ∧
        ∑ e, load xs e * θs e ≤ ∑ e, load xs e * (load xs e * t' e (load xs e)) := by
  intro load τ xs hxs hopt
  have hmc := (CarbonPricingTraffic.section_1_2_toll_polyhedron N uses).2 t t' ht ht' xs hxs hopt
  have hload : ∀ e, 0 ≤ load xs e := fun e => Finset.sum_nonneg fun ip _ => hxs.1 ip
  obtain ⟨θs, hθs, hmin⟩ := CarbonPricingTraffic.section_1_2_min_revenue_tolls N uses τ xs hxs
    (load xs) hload ⟨_, hmc⟩
  exact ⟨θs, hθs, fun θ h0 hw => hmin θ ⟨h0, hw⟩, hmin _ hmc⟩
