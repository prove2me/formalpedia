-- Prove2me | solution 1 for ProbabilityTheory.regDirichletIntegral_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:57:34.337604+00:00
-- url     : https://prove2.me/submissions/10039d58-717c-48fc-bda1-29d59c60f365

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
public import Theorems.hex_d3.hex_83.Thm_DirichletTransform_regDirichletDensity_ofReal_eq
public import Theorems.hex_70.hex_e5.Thm_DirichletTransform_integral_dirichletMeasure_complex


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (f : (ι → ℝ) → ℂ) :
    regDirichletIntegral (fun i ↦ (b i : ℂ)) f =
      (∫ u, f u ∂dirichletMeasure b) / Gamma (∑ i, (b i : ℂ)) := by
  rw [DirichletTransform.integral_dirichletMeasure_complex hb]
  unfold regDirichletIntegral
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with u
  rw [DirichletTransform.regDirichletDensity_ofReal_eq hb]
  ring
end ProbabilityTheory
