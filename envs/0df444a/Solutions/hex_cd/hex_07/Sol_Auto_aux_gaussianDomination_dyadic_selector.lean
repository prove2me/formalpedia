-- Prove2me | solution 1 for Auto.aux_gaussianDomination_dyadic_selector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:42.249113+00:00
-- url     : https://prove2.me/submissions/a49957d1-9942-440b-a910-d810903e6113

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c7.hex_79.Thm_Auto_aux_gaussianDomination_exists_dyadic_upper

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
    ∃ m : ℕ, y ≤ (2 : ℝ) ^ m ∧ (m = 0 ∨ (2 : ℝ) ^ (m - 1) < y) := by
  let m : ℕ := Nat.find (aux_gaussianDomination_exists_dyadic_upper y)
  have hm : y ≤ (2 : ℝ) ^ m := Nat.find_spec (aux_gaussianDomination_exists_dyadic_upper y)
  refine ⟨m, hm, ?_⟩
  by_cases hm0 : m = 0
  · exact Or.inl hm0
  · right
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    apply lt_of_not_ge
    intro hle
    have hmin : m ≤ m - 1 := Nat.find_min' (aux_gaussianDomination_exists_dyadic_upper y) hle
    exact (Nat.not_le_of_gt (Nat.sub_lt hmpos (by norm_num))) hmin
end Auto
