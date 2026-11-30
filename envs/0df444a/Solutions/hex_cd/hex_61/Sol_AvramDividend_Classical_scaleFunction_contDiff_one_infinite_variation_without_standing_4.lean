-- Prove2me | solution 4 for AvramDividend.Classical.scaleFunction_contDiff_one_infinite_variation_without_standing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-20T23:20:51.254078+00:00
-- url     : https://prove2.me/submissions/1a45619b-7eac-4f0f-a4a9-63b7fe62728d

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_8e.hex_c2.Thm_AvramDividend_Classical_unbounded_esscher_ratio_bound
import Theorems.hex_08.hex_83.Thm_AvramDividend_Classical_unbounded_tilted_scale_absolute_continuity
import Theorems.hex_64.hex_de.Thm_AvramDividend_Classical_unbounded_tilted_log_derivative_integrable_at_infinity
import Theorems.hex_49.hex_ac.Thm_AvramDividend_Classical_unbounded_esscher_excursion_integrated_scale_representation
import Theorems.hex_5b.hex_51.Thm_AvramDividend_Classical_excursion_integral_scale_derivative
import Theorems.hex_53.hex_50.Thm_AvramDividend_Classical_contDiffOn_one_of_deriv_eq_continuous_product_Ioi

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hvar : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂X.ν) = ⊤) :
    ContDiffOn ℝ 1 W (Ioi 0) := by
  have hnbv : ¬ X.BoundedVariation := by
    intro hbv
    have hsmall : (∫⁻ y in Ioo (-1 : ℝ) 0,
        ENNReal.ofReal |y| ∂X.ν) < ⊤ := hbv.2
    rw [hvar] at hsmall
    exact lt_irrefl _ hsmall
  obtain ⟨φ, μ, hφ, hnull, hfin, hμcont, hexp⟩ :=
    unbounded_esscher_excursion_integrated_scale_representation
      X q hq W hW hnbv
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt W (W x * (φ + μ.real (Ici x))) x :=
    excursion_integral_scale_derivative W φ μ hμcont hexp
  have hconst : ContinuousOn (fun _ : ℝ => φ) (Ioi 0) :=
    continuous_const.continuousOn
  have hg : ContinuousOn (fun x : ℝ => φ + μ.real (Ici x)) (Ioi 0) :=
    hconst.add hμcont
  have hderiv' : ∀ x : ℝ, 0 < x →
      HasDerivAt W ((φ + μ.real (Ici x)) * W x) x := by
    intro x hx
    have hx' := hderiv x hx
    have hcomm : W x * (φ + μ.real (Ici x)) = (φ + μ.real (Ici x)) * W x :=
      mul_comm _ _
    rw [hcomm] at hx'
    exact hx'
  exact contDiffOn_one_of_deriv_eq_continuous_product_Ioi W
    (fun x : ℝ => φ + μ.real (Ici x)) hg hderiv'
