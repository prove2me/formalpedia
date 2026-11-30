-- Prove2me | solution 1 for OlevskiiGram.parsevalFrame_active_norm_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:29:52.030827+00:00
-- url     : https://prove2.me/submissions/15a9d408-5352-42df-b9fc-3ca572653dc4

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_a5.hex_0b.Thm_OlevskiiGram_parsevalFrame_realDot_self
import Theorems.hex_0a.hex_78.Thm_OlevskiiGram_activeConstraintCount_ge_card_of_span_top
import Theorems.hex_49.hex_00.Thm_OlevskiiGram_activeConstraint_sum_sq_eq_count

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (x : n → ℝ)
    (hspan : activeConstraintSpan u x = ⊤) :
    (Fintype.card n : ℝ) ≤ realDot x x := by
  classical
  have hcount_nat : Fintype.card n ≤ activeConstraintCount u x :=
    activeConstraintCount_ge_card_of_span_top u x hspan
  have hcount : (Fintype.card n : ℝ) ≤ (activeConstraintCount u x : ℝ) := by
    exact_mod_cast hcount_nat
  have hactive_sum :
      (∑ j ∈ activeConstraintIndexSet u x, (realDot x (u j)) ^ 2) =
        (activeConstraintCount u x : ℝ) :=
    activeConstraint_sum_sq_eq_count u x
  have hsubset_sum :
      (∑ j ∈ activeConstraintIndexSet u x, (realDot x (u j)) ^ 2) ≤
        ∑ j, (realDot x (u j)) ^ 2 := by
    exact Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (realDot x (u j))
  calc
    (Fintype.card n : ℝ) ≤ (activeConstraintCount u x : ℝ) := hcount
    _ = ∑ j ∈ activeConstraintIndexSet u x, (realDot x (u j)) ^ 2 := hactive_sum.symm
    _ ≤ ∑ j, (realDot x (u j)) ^ 2 := hsubset_sum
    _ = realDot x x := (parsevalFrame_realDot_self u hparseval x).symm
end OlevskiiGram
