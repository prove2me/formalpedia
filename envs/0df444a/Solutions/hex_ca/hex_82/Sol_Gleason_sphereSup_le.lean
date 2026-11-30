-- Prove2me | solution 1 for Gleason.sphereSup_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:16:03.639427+00:00
-- url     : https://prove2.me/submissions/0a0b63b6-1147-4c63-ae4c-d7e4d0d5a77c

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_0b.hex_e4.Thm_Gleason_sphere_nonempty

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
namespace Gleason
theorem _root_.solution {M : ℝ} (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M) :
    sphereSup f ≤ M := by
  refine csSup_le sphere_nonempty ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hM u (mem_sphere_zero_iff_norm.mp hu)
end Gleason
