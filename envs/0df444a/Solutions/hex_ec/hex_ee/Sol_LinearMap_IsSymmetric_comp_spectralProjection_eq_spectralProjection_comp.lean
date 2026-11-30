-- Prove2me | solution 1 for LinearMap.IsSymmetric.comp_spectralProjection_eq_spectralProjection_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:17.969983+00:00
-- url     : https://prove2.me/submissions/49c7d05b-c59e-47c6-b8b1-76240af02da0

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_8a.hex_58.Thm_LinearMap_IsSymmetric_map_mem_spectralSubspace
import Theorems.hex_a6.hex_92.Thm_LinearMap_IsSymmetric_map_mem_spectralSubspace_orthogonal
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
theorem _root_.solution {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) (I : Set ℝ) :
    A.comp (hA.spectralProjection hn I) =
      (hA.spectralProjection hn I).comp A := by
  ext x
  let S : Submodule 𝕜 E := hA.spectralSubspace hn I
  have hmem : A (hA.spectralProjection hn I x) ∈ S := by
    exact hA.map_mem_spectralSubspace hn I
      (by
        unfold spectralProjection
        exact Submodule.starProjection_apply_mem S x)
  have hxorth : x - hA.spectralProjection hn I x ∈ Sᗮ := by
    unfold spectralProjection
    exact Submodule.sub_starProjection_mem_orthogonal x
  have hortho : A x - A (hA.spectralProjection hn I x) ∈ Sᗮ := by
    simpa [map_sub, S] using hA.map_mem_spectralSubspace_orthogonal hn I hxorth
  change A (hA.spectralProjection hn I x) = hA.spectralProjection hn I (A x)
  symm
  unfold spectralProjection
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem hortho
end LinearMap.IsSymmetric
