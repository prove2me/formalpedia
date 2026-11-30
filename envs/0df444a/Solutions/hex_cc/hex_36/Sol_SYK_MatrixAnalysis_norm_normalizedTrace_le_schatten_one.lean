-- Prove2me | solution 1 for SYK.MatrixAnalysis.norm_normalizedTrace_le_schatten_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:51.122129+00:00
-- url     : https://prove2.me/submissions/4b3fe3c9-c3a5-4852-b5cd-a8e5bc6b77d2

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
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
namespace SYK.MatrixAnalysis.PositiveTrace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SYK.MatrixAnalysis.PositiveTrace
open scoped Matrix.Norms.L2Operator
namespace SYK.MatrixAnalysis.ExpAux
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
section
open scoped ComplexOrder
end
end SYK.MatrixAnalysis.ExpAux
namespace SYK.MatrixAnalysis.SVDAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
open Polynomial
private theorem singularValues_sum_rpow (T : E →ₗ[𝕜] E) {p : ℝ} (hp : 0 < p) :
    T.singularValues.sum (fun _ s => s ^ p) =
      ∑ i : Fin (Module.finrank 𝕜 E), sv T i ^ p := by
  unfold sv
  have hfin : (∑ i : Fin (Module.finrank 𝕜 E), T.singularValues (i : ℕ) ^ p) =
      ∑ i ∈ Finset.range (Module.finrank 𝕜 E), T.singularValues i ^ p := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hfin]
  refine T.singularValues.sum_of_support_subset
    (s := Finset.range (Module.finrank 𝕜 E)) ?_ (fun _ (s : ℝ) => s ^ p) ?_
  · intro i hi
    by_contra h
    have hz := T.singularValues_of_finrank_le (Nat.le_of_not_gt (Finset.mem_range.not.mp h))
    exact (Finsupp.mem_support_iff.mp hi) hz
  · intro i hi
    simp [Real.zero_rpow hp.ne']
end SYK.MatrixAnalysis.SVDAux
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
namespace SYK.MatrixAnalysis
namespace Schatten
variable {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end Schatten
namespace SchattenAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
private theorem norm_trace_le (T : E →ₗ[𝕜] E) :
    ‖LinearMap.trace 𝕜 E T‖ ≤
      ∑ i : Fin (Module.finrank 𝕜 E), T.singularValues i := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  rw [T.trace_eq_sum_inner b]
  calc
    ‖∑ i, ⟪b i, T (b i)⟫_𝕜‖ ≤ (∑ i, ‖⟪b i, T (b i)⟫_𝕜‖) :=
      norm_sum_le _ _
    _ ≤ (∑ i, ‖T (b i)‖) := by
      apply Finset.sum_le_sum
      intro i _
      simpa using (norm_inner_le_norm (b i) (T (b i)))
    _ = (∑ i : Fin (Module.finrank 𝕜 E), T.singularValues i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [T.singularValues_fin rfl, norm_eq_sqrt_re_inner (𝕜 := 𝕜)]
      congr 1
      rw [← T.adjoint_inner_left (b i) (T (b i))]
      change RCLike.re ⟪(T.adjoint ∘ₗ T) (b i), b i⟫_𝕜 =
        T.isSymmetric_adjoint_comp_self.eigenvalues rfl i
      rw [T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i]
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp
end SchattenAux
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
private theorem normalizedSchattenNorm_eq_sum {p : ℝ} (hp : 0 < p) (A : Matrix n n 𝕜) :
    normalizedSchattenNorm p A =
      ((∑ i, SVDAux.sv (Matrix.toEuclideanLin A) i ^ p) / (Fintype.card n : ℝ)) ^ (1 / p) := by
  unfold normalizedSchattenNorm Schatten.normalizedNorm Schatten.powerSum
  rw [SVDAux.singularValues_sum_rpow _ hp,
    show (Module.finrank 𝕜 (EuclideanSpace 𝕜 n) : ℝ) = Fintype.card n by
      rw [finrank_euclideanSpace]]
private theorem trace_eq_trace_toEuclideanLin (A : Matrix n n 𝕜) :
    A.trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) (Matrix.toEuclideanLin A) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace 𝕜 (EuclideanSpace.basisFun n 𝕜).toBasis,
    LinearMap.toMatrix_toLin]
section WordBounds
open scoped Nat
section
open scoped ComplexOrder
end
end WordBounds
end
end SYK.MatrixAnalysis
end
end
end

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
namespace SYK.MatrixAnalysis
theorem _root_.solution [Nonempty n]
    (A : Matrix n n 𝕜) :
    ‖normalizedTrace A‖ ≤ normalizedSchattenNorm 1 A := by
  have hN : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [normalizedSchattenNorm_eq_sum one_pos, div_one, Real.rpow_one, normalizedTrace, norm_mul,
    norm_inv, RCLike.norm_natCast, trace_eq_trace_toEuclideanLin, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hN.le
  simpa [SVDAux.sv] using SchattenAux.norm_trace_le (Matrix.toEuclideanLin A)
end SYK.MatrixAnalysis
