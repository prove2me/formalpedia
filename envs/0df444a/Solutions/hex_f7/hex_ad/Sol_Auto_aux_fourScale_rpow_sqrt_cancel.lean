-- Prove2me | solution 1 for Auto.aux_fourScale_rpow_sqrt_cancel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:56:11.961213+00:00
-- url     : https://prove2.me/submissions/050539e0-69b8-4e3f-b8ec-075d72534b69

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_98.hex_3b.Thm_Auto_aux_rpow_neg_half_mul_sqrt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (c : ℂ) (g : ℝ)
    (hg : 0 ≤ g) (hzero : g = 0 → c = 0) :
    (c * ((g ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) = c := by
  by_cases hgzero : g = 0
  · rw [hzero hgzero]
    simp
  · have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hgzero)
    have hscalar : g ^ (-(1 / 2 : ℝ)) * Real.sqrt g = 1 :=
      aux_rpow_neg_half_mul_sqrt g hgpos
    have hscalarC : ((g ^ (-(1 / 2 : ℝ)) * Real.sqrt g : ℝ) : ℂ) = 1 := by
      exact_mod_cast hscalar
    calc
      (c * ((g ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) =
          c * ((g ^ (-(1 / 2 : ℝ)) * Real.sqrt g : ℝ) : ℂ) := by
            push_cast
            ring
      _ = c := by rw [hscalarC, mul_one]
end Auto
