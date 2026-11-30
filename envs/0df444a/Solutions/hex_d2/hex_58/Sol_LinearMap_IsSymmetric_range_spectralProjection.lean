-- Prove2me | solution 1 for LinearMap.IsSymmetric.range_spectralProjection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:08.052506+00:00
-- url     : https://prove2.me/submissions/6e20bb52-64e1-4011-904d-89c4fe8fa73d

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
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) :
    (hA.spectralProjection hn I).range = hA.spectralSubspace hn I := by
  unfold spectralProjection
  change
    LinearMap.range (((hA.spectralSubspace hn I).starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      hA.spectralSubspace hn I
  exact Submodule.range_starProjection (hA.spectralSubspace hn I)
end LinearMap.IsSymmetric
