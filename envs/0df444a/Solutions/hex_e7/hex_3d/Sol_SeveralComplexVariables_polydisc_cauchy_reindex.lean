-- Prove2me | solution 1 for SeveralComplexVariables.polydisc_cauchy_reindex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:42:34.057373+00:00
-- url     : https://prove2.me/submissions/0eb6b5b3-c1fa-45c1-a81e-a9499df60b2b

module
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_97.hex_8a.Def_SeveralComplexVariables_Reindex
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_18.hex_66.Thm_SeveralComplexVariables_polydisc_cauchyWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Function MeasureTheory Set
open scoped Classical Real
open SeveralComplexVariables
variable {ι κ F : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
omit [Fintype ι]
namespace SeveralComplexVariables
theorem _root_.solution {n : ℕ} (e : Fin n ≃ ι)
    {f : (ι → ℂ) → F} {c w : ι → ℂ} {R : ι → ℝ}
    (hR : ∀ i, 0 < R i) (hw : ∀ i, ‖w i - c i‖ < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i)) :
    ((2 * π * I : ℂ) ^ n)⁻¹ • torusIntegral
      (fun z => (∏ i, (z i - w (e i))⁻¹) • f (z ∘ e.symm)) (c ∘ e) (R ∘ e) = f w := by
  have hm : MapsTo (fun z => z ∘ e.symm)
      (closedPolydiscWithRadii (c ∘ e) (R ∘ e)) (closedPolydiscWithRadii c R) := by
    intro z hz j hj
    simpa only [comp_apply, e.apply_symm_apply] using hz (e.symm j) (mem_univ _)
  have hc := hfc.comp (continuous_pi (fun j => continuous_apply (e.symm j))).continuousOn hm
  have ha : ∀ z ∈ closedPolydiscWithRadii (c ∘ e) (R ∘ e), ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x ∘ e.symm)) (z i) := by
    intro z hz i
    simpa only [update_comp_equiv, Equiv.symm_symm, comp_apply, e.symm_apply_apply] using
      hfa (z ∘ e.symm) (hm hz) (e i)
  have hew : (w ∘ e) ∘ e.symm = w := by funext j; simp
  simpa only [comp_apply, hew] using
    polydisc_cauchyWithRadii (f := fun z => f (z ∘ e.symm))
      (c := c ∘ e) (w := w ∘ e) (R := R ∘ e) (fun i => hR (e i))
      (fun i => hw (e i)) hc ha
end SeveralComplexVariables
