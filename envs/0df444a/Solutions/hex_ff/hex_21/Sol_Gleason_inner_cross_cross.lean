-- Prove2me | solution 1 for Gleason.inner_cross_cross
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:20:28.041623+00:00
-- url     : https://prove2.me/submissions/730d2154-7ab3-4004-8bc9-952fd810bbe8

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_32.hex_a4.Thm_Gleason_real_inner_eq_dotProduct
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (u v w x : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross u v, cross w x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [real_inner_eq_dotProduct, coe_cross, cross_dot_cross]
end Gleason
