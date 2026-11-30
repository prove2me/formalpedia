-- Prove2me | solution 1 for SeveralComplexVariables.torusIntegrable_cauchyKernelWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:50.961328+00:00
-- url     : https://prove2.me/submissions/e8681dbc-894b-4b57-a44a-6f3cf4db0d18

module
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Theorems.hex_19.hex_9f.Thm_SeveralComplexVariables_cauchyKernel_ne_zero_on_torusWithRadii
public import Theorems.hex_b8.hex_64.Thm_SeveralComplexVariables_continuous_torusMapWithRadii
public import Theorems.hex_de.hex_bc.Thm_SeveralComplexVariables_torusMap_mem_closedPolydiscWithRadii


set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {n : ℕ} {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ} {R : Fin n → ℝ}
    (hR : ∀ i, 0 < R i) (hw : ∀ i, ‖w i - c i‖ < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R)) :
    TorusIntegrable (fun z => (∏ i, (z i - w i)⁻¹) • f z) c R := by
  have hmaps : MapsTo (torusMap c R)
      (Icc (0 : Fin n → ℝ) fun _ => 2 * π) (closedPolydiscWithRadii c R) :=
    fun θ _ => torusMap_mem_closedPolydiscWithRadii (fun i => (hR i).le) θ
  have hfθ : ContinuousOn (fun θ => f (torusMap c R θ))
      (Icc (0 : Fin n → ℝ) fun _ => 2 * π) :=
    hfc.comp (continuous_torusMapWithRadii c R).continuousOn hmaps
  have hker : ContinuousOn
      (fun θ : Fin n → ℝ => (∏ i, (torusMap c R θ i - w i)⁻¹))
      (Icc (0 : Fin n → ℝ) fun _ => 2 * π) := by
    refine continuousOn_finsetProd _ fun i _ => ?_
    refine ((((continuous_apply i).comp (continuous_torusMapWithRadii c R)).continuousOn).sub
      continuousOn_const).inv₀ ?_
    intro θ _
    exact sub_ne_zero.2 (cauchyKernel_ne_zero_on_torusWithRadii hR (hw i))
  exact (hker.smul hfθ).integrableOn_compact isCompact_Icc
end SeveralComplexVariables
