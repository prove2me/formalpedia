-- Prove2me | Theorems.hex_3f.hex_45.Thm_P2M_SYK_MatrixAnalysis_eigenvalues_adjoint_comp_self_of_positive__4c5a24c4fb2a
-- name    : P2M_SYK_MatrixAnalysis_eigenvalues_adjoint_comp_self_of_positive__4c5a24c4fb2a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:39.686576+00:00
-- url     : https://prove2.me/theorems/3f45545a-fff4-5ff1-adfe-116b31a45d28
-- title:
--   P2 M SYK Matrix Analysis eigenvalues adjoint comp self of positive  4c5a24c4fb2a: P2 M SYK Matrix Analysis eigenvalues adjoint comp self of positive  4c5a24c4fb2a
-- statement:
--   For a positive operator, the eigenvalues of `T†T` are the squares of those of `T`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L794-L804
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L794-L804

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open SYK SYK.MatrixAnalysis
open scoped InnerProductSpace
open Finset
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem P2M_SYK_MatrixAnalysis_eigenvalues_adjoint_comp_self_of_positive__4c5a24c4fb2a (T : E →ₗ[𝕜] E) (hT : T.IsPositive) :
    T.isSymmetric_adjoint_comp_self.eigenvalues rfl =
      fun i => (hT.isSymmetric.eigenvalues rfl i) ^ 2 := by sorry

alias «SYK».«MatrixAnalysis».«eigenvalues_adjoint_comp_self_of_positive'» := P2M_SYK_MatrixAnalysis_eigenvalues_adjoint_comp_self_of_positive__4c5a24c4fb2a
