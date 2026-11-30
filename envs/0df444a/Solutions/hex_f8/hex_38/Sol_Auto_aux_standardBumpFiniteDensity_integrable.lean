-- Prove2me | solution 1 for Auto.aux_standardBumpFiniteDensity_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:37:47.884163+00:00
-- url     : https://prove2.me/submissions/d7f19c9b-a312-4123-807f-7e87c13c26c5

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_13.hex_b8.Thm_Auto_aux_standardBumpBaseDensity_integrable
public import Theorems.hex_68.hex_f3.Thm_Auto_aux_standardBumpIntervalDensity_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) :
    Integrable (aux_standardBumpFiniteDensity n) := by
  induction n with
  | zero => exact aux_standardBumpBaseDensity_integrable
  | succ n ih =>
      rw [aux_standardBumpFiniteDensity]
      exact ih.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ)
        (aux_standardBumpIntervalDensity_integrable _)
end Auto
