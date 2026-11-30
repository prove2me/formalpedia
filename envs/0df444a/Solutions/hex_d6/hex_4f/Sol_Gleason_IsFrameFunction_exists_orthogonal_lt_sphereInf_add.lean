-- Prove2me | solution 1 for Gleason.IsFrameFunction.exists_orthogonal_lt_sphereInf_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:01.087199+00:00
-- url     : https://prove2.me/submissions/4ea78e8b-7573-4723-8e1a-dd85ef7f6a70

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_fd.hex_2d.Thm_Gleason_IsFrameFunction_exists_orthogonal_lt
public import Theorems.hex_2f.hex_b2.Thm_Gleason_le_sphereSup
public import Theorems.hex_a1.hex_97.Thm_Gleason_exists_lt_sphereInf_add

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
namespace Gleason
namespace IsFrameFunction
theorem _root_.solution {W M : ℝ}
    (hf : IsFrameFunction ℝ f W) (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    {ξ : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) (hfs : sphereSup f - ξ < f s) :
    ∃ t : EuclideanSpace ℝ (Fin 3), ‖t‖ = 1 ∧ ⟪s, t⟫_ℝ = 0 ∧ f t < sphereInf f + ξ :=
  hf.exists_orthogonal_lt (fun _ hu => le_sphereSup hM hu)
    (fun _ hδ => exists_lt_sphereInf_add hδ) hs hfs
end IsFrameFunction
end Gleason
