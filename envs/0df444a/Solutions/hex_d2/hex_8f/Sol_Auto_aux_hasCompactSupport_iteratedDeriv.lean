-- Prove2me | solution 1 for Auto.aux_hasCompactSupport_iteratedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:33:43.01043+00:00
-- url     : https://prove2.me/submissions/89e6ddb8-0b98-4914-bae0-a8b034c178e5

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
theorem _root_.solution (zeta : ℝ → ℂ)
    (hzeta : HasCompactSupport zeta) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n zeta) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hzeta
  | succ n hn =>
      rw [iteratedDeriv_succ]
      exact hn.deriv
end Auto
