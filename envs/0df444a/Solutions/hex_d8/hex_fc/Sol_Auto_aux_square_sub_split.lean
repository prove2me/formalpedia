-- Prove2me | solution 1 for Auto.aux_square_sub_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:17:51.413927+00:00
-- url     : https://prove2.me/submissions/dce27077-66de-4227-a082-05d5edf428bb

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
theorem _root_.solution (N i : ℕ) (hi : i ≤ N) :
    i ^ 2 + (N - i) ^ 2 ≤ N ^ 2 := by
  have hsum : i + (N - i) = N := Nat.add_sub_of_le hi
  nlinarith
end Auto
