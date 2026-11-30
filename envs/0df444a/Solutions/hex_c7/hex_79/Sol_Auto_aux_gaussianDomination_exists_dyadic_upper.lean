-- Prove2me | solution 1 for Auto.aux_gaussianDomination_exists_dyadic_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:11.733145+00:00
-- url     : https://prove2.me/submissions/0429fe18-c6c7-4c62-aa73-9625720de8ea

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
theorem _root_.solution (y : ℝ) :
    ∃ m : ℕ, y ≤ (2 : ℝ) ^ m := by
  have h_eventually : ∀ᶠ m : ℕ in atTop, y ≤ (2 : ℝ) ^ m :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop y
  exact h_eventually.exists
end Auto
