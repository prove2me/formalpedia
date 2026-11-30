-- Prove2me | solution 1 for Auto.aux_standardBump_sinc_tail_abs_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:00.473554+00:00
-- url     : https://prove2.me/submissions/26338542-4758-46a8-befe-df0977509374

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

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
    |∏ i ∈ Finset.range n,
      Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ (i + 1))| ≤ 1 := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_one
  · intro i hi
    exact abs_nonneg _
  · intro i hi
    exact Real.abs_sinc_le_one _
end Auto
