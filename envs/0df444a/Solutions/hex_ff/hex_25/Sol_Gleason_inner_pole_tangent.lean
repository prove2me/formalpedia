-- Prove2me | solution 1 for Gleason.inner_pole_tangent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:27:32.853718+00:00
-- url     : https://prove2.me/submissions/3c5829a6-f825-4a2a-8d9e-83be0198acbe

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he
namespace Gleason
theorem _root_.solution (z : ℂ) : ⟪p, tangent e₁ e₂ z⟫_ℝ = 0 := by
  obtain ⟨-, -, -, h01, h02, -⟩ := orthonormal_triple_iff.mp he
  simp [tangent, inner_add_right, inner_smul_right, h01, h02]
end Gleason
