-- Prove2me | Theorems.hex_30.hex_3c.Thm_SYK_MatrixAnalysis_singularValues_of_positive
-- name    : SYK.MatrixAnalysis.singularValues_of_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:41.664909+00:00
-- url     : https://prove2.me/theorems/303c46a4-fac4-593b-8e96-ea44e8a87c26
-- title:
--   Matrix Analysis: singular Values of positive
-- statement:
--   The Matrix Analysis construction uses the singular Values of positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L806-L810
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L806-L810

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

theorem SYK.MatrixAnalysis.singularValues_of_positive (T : E →ₗ[𝕜] E) (hT : T.IsPositive)
    (i : Fin (Module.finrank 𝕜 E)) :
    T.singularValues i = hT.isSymmetric.eigenvalues rfl i := by sorry
