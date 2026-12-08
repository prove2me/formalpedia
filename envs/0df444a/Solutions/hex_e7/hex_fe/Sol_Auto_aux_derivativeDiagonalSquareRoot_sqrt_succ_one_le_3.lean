-- Prove2me | solution 3 for Auto.aux_derivativeDiagonalSquareRoot_sqrt_succ_one_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:10:09.3577+00:00
-- url     : https://prove2.me/submissions/78142f64-905a-45c2-823d-f3b0f333285f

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
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
