-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_2_emission_curve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:00:22.931091+00:00
-- url     : https://prove2.me/submissions/f9c7ee6f-84f9-4e76-b57c-e7b131da05c9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
import Theorems.hex_14.hex_c9.Thm_CarbonPricingTraffic_equilibrium_edge_loads_unique_general

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t : E → ℝ → ℝ)
    (hcont : ∀ e, Continuous (t e)) (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    ∃ Γ Θ : ℝ → ℝ, AntitoneOn Γ (Set.Ici 0) ∧
      ∀ l : ℝ, 0 ≤ l → (N.WE1 τ g0 l).Nonempty ∧
        ∀ x ∈ N.WE1 τ g0 l, N.G1 g0 x = Γ l ∧ ∑ ip, τ x ip * x ip = Θ l := by
  intro load τ g0
  have hexch : ∀ (f : E → ℝ) (w : N.Flow),
      ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), f e) * w ip = ∑ e, f e * load w e := by
    intro f w
    simp only [Finset.sum_mul, Finset.sum_filter, load]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  -- τ is monotone
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x _ y _
    have e1 : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) =
        ∑ e, (t e (load x e) - t e (load y e)) * (load x e - load y e) := by
      have hτw : ∀ z w : N.Flow, ∑ ip, τ z ip * w ip = ∑ e, t e (load z e) * load w e :=
        fun z w => hexch (fun e => t e (load z e)) w
      have : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) =
          (∑ ip, τ x ip * x ip - ∑ ip, τ x ip * y ip) - (∑ ip, τ y ip * x ip - ∑ ip, τ y ip * y ip) := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
      rw [this, hτw, hτw, hτw, hτw]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e1]
    refine Finset.sum_nonneg fun e _ => ?_
    rcases lt_trichotomy (load x e) (load y e) with h | h | h
    · have := hmono e h; nlinarith
    · rw [h]; ring_nf; exact le_rfl
    · have := hmono e h; nlinarith
  -- existence
  have hτc : Continuous τ := by
    refine continuous_pi fun ip => ?_
    refine continuous_finset_sum _ fun e _ => (hcont e).comp ?_
    exact continuous_finset_sum _ fun k _ => continuous_apply k
  have hex : ∀ l : ℝ, (N.WE1 τ g0 l).Nonempty := by
    intro l
    have hc : ContinuousOn (Inst.pricedCost τ (N.single g0) (fun _ => l)) N.feasible := by
      apply Continuous.continuousOn
      refine continuous_pi fun ip => ?_
      show Continuous fun a => τ a ip + ∑ j : Unit, l * N.single g0 j a ip
      exact ((continuous_apply ip).comp hτc).add (continuous_finset_sum _ fun j _ => (show Continuous fun _ : N.Flow => l * g0 ip from continuous_const))
    obtain ⟨x, -, -, hW⟩ := lemma_3_1_wardrop_existence N _ hc
    exact ⟨x, hW⟩
  classical
  let Γ : ℝ → ℝ := fun l => N.G1 g0 (hex l).some
  let Θ : ℝ → ℝ := fun l => ∑ ip, τ (hex l).some ip * (hex l).some ip
  have huniq := equilibrium_edge_loads_unique_general N uses t hmono ge
  refine ⟨Γ, Θ, ?_, fun l _ => ⟨hex l, fun x hx => ?_⟩⟩
  · intro l₁ hl₁ l₂ hl₂ hle
    rcases hle.lt_or_eq with hlt | heq
    · exact (lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => g0) (fun _ => l₁) (fun _ => l₂)
        (hex l₁).some (hex l₂).some (hex l₁).some_mem (hex l₂).some_mem).2.2 ()
        (fun k hk => absurd rfl hk) hlt
    · rw [heq]
  · obtain ⟨-, h2, h3⟩ := huniq l x hx (hex l).some (hex l).some_mem
    exact ⟨h2, h3⟩
