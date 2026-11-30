-- Prove2me | solution 1 for Gleason.orthonormal_triple_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:08:55.082272+00:00
-- url     : https://prove2.me/submissions/f04bf493-3856-49e5-997d-cf9b500fb988

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution {x y z : EuclideanSpace ℝ (Fin 3)} :
    Orthonormal ℝ ![x, y, z] ↔ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧
      ⟪x, y⟫_ℝ = 0 ∧ ⟪x, z⟫_ℝ = 0 ∧ ⟪y, z⟫_ℝ = 0 := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 3), ⟪v, v⟫_ℝ = 1 ↔ ‖v‖ = 1 := by
    intro v
    rw [real_inner_self_eq_norm_sq]
    constructor
    · intro h; nlinarith [norm_nonneg v]
    · intro h; rw [h]; norm_num
  rw [orthonormal_iff_ite]
  constructor
  · intro h
    refine ⟨(hn x).mp (by simpa using h 0 0), (hn y).mp (by simpa using h 1 1),
      (hn z).mp (by simpa using h 2 2), by simpa using h 0 1, by simpa using h 0 2,
      by simpa using h 1 2⟩
  · rintro ⟨hx, hy, hz, hxy, hxz, hyz⟩ i j
    have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm, hxy]
    have hzx : ⟪z, x⟫_ℝ = 0 := by rw [real_inner_comm, hxz]
    have hzy : ⟪z, y⟫_ℝ = 0 := by rw [real_inner_comm, hyz]
    fin_cases i <;> fin_cases j <;> simp [hx, hy, hz, hxy, hxz, hyz, hyx, hzx, hzy]
end Gleason
