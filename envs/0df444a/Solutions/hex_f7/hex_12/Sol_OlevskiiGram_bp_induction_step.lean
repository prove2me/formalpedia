-- Prove2me | solution 1 for OlevskiiGram.bp_induction_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:41:17.822218+00:00
-- url     : https://prove2.me/submissions/81ff5160-f6eb-4aba-b907-9a45da63d7b7

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_b2.hex_42.Thm_OlevskiiGram_bp_induction_lhs_identity
import Theorems.hex_19.hex_50.Thm_OlevskiiGram_bp_induction_rhs_identity

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    (s xPrev xCur : ℕ → ℝ) (m : ℕ)
    (hmax :
      (∑ i ∈ Finset.range m, (s i - s m) * xCur i ^ 2) ≥
        ∑ i ∈ Finset.range m, (s i - s m) * xPrev i ^ 2)
    (hprev :
      (∑ i ∈ Finset.range m, (s i - s m) * xPrev i ^ 2) ≥
        ∑ i ∈ Finset.range m, (s i - s m))
    (hnorm :
      (m + 1 : ℝ) ≤ ∑ i ∈ Finset.range (m + 1), xCur i ^ 2)
    (hgap : 0 ≤ s m - s (m + 1)) :
    (∑ i ∈ Finset.range (m + 1), (s i - s (m + 1)) * xCur i ^ 2) ≥
      ∑ i ∈ Finset.range (m + 1), (s i - s (m + 1)) := by
  rw [bp_induction_lhs_identity s xCur m]
  rw [bp_induction_rhs_identity s m]
  exact add_le_add (hprev.trans hmax)
    (mul_le_mul_of_nonneg_left hnorm hgap)
end OlevskiiGram
