-- Prove2me | solution 1 for LinearMap.IsSymmetric.norm_spectralProjection_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T13:49:29.782484+00:00
-- url     : https://prove2.me/submissions/9a339e1f-d411-4cfd-ab0e-6b863985abfa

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
theorem _root_.solution {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) (I : Set ℝ) (x : E) :
    ‖hA.spectralProjection hn I x‖ ≤ ‖x‖ := by
  exact Submodule.norm_starProjection_apply_le (hA.spectralSubspace hn I) x

