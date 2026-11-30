-- Prove2me | solution 2 for Auto.aux_standardBumpFiniteDensity_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:07:38.703622+00:00
-- url     : https://prove2.me/submissions/e4362245-909f-4bb3-b3f5-1aff2cb82465

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_61.hex_c3.Thm_Auto_aux_standardBumpRadius_nonneg
public import Theorems.hex_6e.hex_ae.Thm_Auto_aux_standardBumpBaseDensity_nonneg
public import Theorems.hex_52.hex_10.Thm_Auto_aux_standardBumpIntervalDensity_nonneg
public import Theorems.hex_88.hex_eb.Thm_Auto_aux_standardBumpConvolution_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (x : ℝ) :
    0 ≤ aux_standardBumpFiniteDensity n x := by
  induction n generalizing x with
  | zero => simpa [aux_standardBumpFiniteDensity] using aux_standardBumpBaseDensity_nonneg x
  | succ n ih =>
      rw [aux_standardBumpFiniteDensity]
      exact aux_standardBumpConvolution_nonneg _ _ (fun y => ih y)
        (aux_standardBumpIntervalDensity_nonneg _ (aux_standardBumpRadius_nonneg _)) x
end Auto
