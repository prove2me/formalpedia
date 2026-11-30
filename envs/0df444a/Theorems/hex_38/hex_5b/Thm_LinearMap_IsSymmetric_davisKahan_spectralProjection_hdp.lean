-- Prove2me | Theorems.hex_38.hex_5b.Thm_LinearMap_IsSymmetric_davisKahan_spectralProjection_hdp
-- name    : LinearMap.IsSymmetric.davisKahan_spectralProjection_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:53:06.609269+00:00
-- url     : https://prove2.me/theorems/385bd199-1f87-51e8-956a-90a1fb962de7
-- title:
--   Is Symmetric: davis Kahan spectral Projection hdp
-- statement:
--   HDP Lemma 4.1.16, Davis-Kahan inequality for spectral projections.  If `I` and `J`
--   are `δ`-separated real sets and `I` is an interval, then the spectral projections onto the
--   eigenvectors with eigenvalues in `I` and `J` satisfy `‖QP‖ ≤ ‖A - B‖ / δ`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L713-L802
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Perturb.lean#L713-L802

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}

theorem LinearMap.IsSymmetric.davisKahan_spectralProjection_hdp {n : ℕ}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hn : finrank 𝕜 E = n)
    {I J : Set ℝ} {δ : ℝ} (hI_interval : Set.OrdConnected I) (hδ : 0 < δ)
    (hsep : Set.SeparatedBy δ I J) :
    ‖(hB.spectralProjection hn J).toContinuousLinearMap.comp
        (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤
      ‖(A - B).toContinuousLinearMap‖ / δ := by sorry
