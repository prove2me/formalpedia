-- Prove2me | Theorems.hex_01.hex_ea.Thm_SYK_MatrixAnalysis_schatten_holder
-- name    : SYK.MatrixAnalysis.schatten_holder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:37.496994+00:00
-- url     : https://prove2.me/theorems/01ea9b7a-ac78-530d-a2ec-36871eb03e44
-- title:
--   Matrix Analysis: schatten holder
-- statement:
--   Schatten–Hölder for singular value sums over `range (finrank)`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L734-L747
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/SingularValues.lean#L734-L747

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
set_option quotPrecheck false in
local notation "bas" T => (LinearMap.isSymmetric_adjoint_comp_self T).eigenvectorBasis rfl

theorem SYK.MatrixAnalysis.schatten_holder (T S : E →ₗ[𝕜] E) {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hrecip : 1 / r = 1 / p + 1 / q) :
    (∑ i ∈ range (Module.finrank 𝕜 E), (T ∘ₗ S).singularValues i ^ r) ^ (1 / r) ≤
      (∑ i ∈ range (Module.finrank 𝕜 E), T.singularValues i ^ p) ^ (1 / p) *
        (∑ i ∈ range (Module.finrank 𝕜 E), S.singularValues i ^ q) ^ (1 / q) := by sorry
