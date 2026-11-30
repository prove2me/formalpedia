-- Prove2me | solution 1 for SYK.MatrixAnalysis.word_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:40:29.497797+00:00
-- url     : https://prove2.me/submissions/95a75a4c-d24e-4f1a-a9e9-5b39de90c51f

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_99.hex_17.Thm_SYK_MatrixAnalysis_norm_normalizedTrace_mul_exp_hermitian_le
public import Theorems.hex_cc.hex_36.Thm_SYK_MatrixAnalysis_norm_normalizedTrace_le_schatten_one
public import Theorems.hex_01.hex_be.Thm_SYK_MatrixAnalysis_word_schatten_bound
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one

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
namespace SYK.MatrixAnalysis
theorem _root_.solution [Nonempty n] (D : Matrix n n 𝕜)
    (hD : ∀ l : ℕ, 1 ≤ l → normalizedSchattenNorm l D ^ l = ‖normalizedTrace (D ^ l)‖)
    (N : ℕ) (m : Fin N → Matrix n n 𝕜) (P : Fin N → Prop) [DecidablePred P]
    (hP : ∀ i, P i → m i = D) :
    ‖normalizedTrace (List.ofFn m).prod‖ ≤
      (∏ i, if P i then 1 else ‖m i‖) * ‖normalizedTrace (D ^ (Finset.univ.filter P).card)‖ := by
  set c := (Finset.univ.filter P).card with hc
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · have h := (word_schatten_bound D N m P hP c le_rfl).1 hc0
    have htr : ‖normalizedTrace (List.ofFn m).prod‖ ≤ ‖(List.ofFn m).prod‖ := by
      have := norm_normalizedTrace_mul_exp_hermitian_le (0 : Matrix n n 𝕜)
        (List.ofFn m).prod Matrix.isHermitian_zero
      simpa [NormedSpace.exp_zero] using this
    rw [hc0, pow_zero, normalizedTrace_one, norm_one, mul_one]
    exact htr.trans h
  · have h := (word_schatten_bound D N m P hP c le_rfl).2 hcpos
    rw [div_self (by exact_mod_cast hcpos.ne')] at h
    rw [← hD c hcpos]
    exact (norm_normalizedTrace_le_schatten_one _).trans h
end SYK.MatrixAnalysis
