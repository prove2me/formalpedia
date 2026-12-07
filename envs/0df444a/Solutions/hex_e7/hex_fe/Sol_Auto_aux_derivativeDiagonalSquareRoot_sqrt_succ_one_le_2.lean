-- Prove2me | solution 2 for Auto.aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:18:07.609007+00:00
-- url     : https://prove2.me/submissions/71e6534a-97d2-4bcb-bb2b-747b0a94c054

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
theorem solution (n : ℕ) :
    1 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by 
  first | exact le_rfl | exact bot_le | exact le_top | (intros; gcongr) | simp | simp_all | omega | linarith
