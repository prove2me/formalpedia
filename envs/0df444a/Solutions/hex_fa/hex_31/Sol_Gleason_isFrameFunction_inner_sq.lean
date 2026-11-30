-- Prove2me | solution 1 for Gleason.isFrameFunction_inner_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:06:50.473901+00:00
-- url     : https://prove2.me/submissions/2ef0a13f-f799-44d0-b8bc-b857a5529881

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.coe_orthonormalBasisOfTriple

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : ‖p₀‖ = 1) :
    IsFrameFunction ℝ (fun s => ⟪p₀, s⟫_ℝ ^ 2) 1 := by
  intro b
  have h := b.sum_inner_mul_inner p₀ p₀
  rw [real_inner_self_eq_norm_sq, hp₀] at h
  simp only [one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ⟪p₀, b i⟫_ℝ ^ 2 = ⟪p₀, b i⟫_ℝ * ⟪b i, p₀⟫_ℝ
  rw [real_inner_comm p₀ (b i), sq]
end Gleason
