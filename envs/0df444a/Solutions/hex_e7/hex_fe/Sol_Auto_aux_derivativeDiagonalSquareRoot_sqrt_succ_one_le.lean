-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:39:07.075871+00:00
-- url     : https://prove2.me/submissions/b8b6f067-40f7-40a3-858a-b6b98c8f6f98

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
theorem _root_.solution (n : ℕ) :
    1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  apply Real.one_le_sqrt.mpr
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
end Auto
