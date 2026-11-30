-- Prove2me | Theorems.hex_01.hex_be.Thm_SYK_MatrixAnalysis_word_schatten_bound
-- name    : SYK.MatrixAnalysis.word_schatten_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:04.532757+00:00
-- url     : https://prove2.me/theorems/01be8139-5973-5bdb-95a7-6188d53f78bc
-- title:
--   Matrix Analysis: word schatten bound
-- statement:
--   Schatten bound for a word in which the letters in `P` are `D` and the other letters are
--   arbitrary matrices.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L486-L561
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L486-L561

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
open scoped Nat

theorem SYK.MatrixAnalysis.word_schatten_bound [Nonempty n] (D : Matrix n n 𝕜) :
    ∀ (N : ℕ) (m : Fin N → Matrix n n 𝕜) (P : Fin N → Prop) [DecidablePred P],
      (∀ i, P i → m i = D) → ∀ (l : ℝ), ((Finset.univ.filter P).card : ℝ) ≤ l →
      ((Finset.univ.filter P).card = 0 →
          ‖(List.ofFn m).prod‖ ≤ ∏ i, if P i then 1 else ‖m i‖) ∧
        (1 ≤ (Finset.univ.filter P).card →
          normalizedSchattenNorm (l / (Finset.univ.filter P).card) (List.ofFn m).prod ≤
            (∏ i, if P i then 1 else ‖m i‖) *
              normalizedSchattenNorm l D ^ (Finset.univ.filter P).card) := by sorry
