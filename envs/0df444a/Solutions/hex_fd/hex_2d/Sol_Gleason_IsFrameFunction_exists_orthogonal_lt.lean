-- Prove2me | solution 1 for Gleason.IsFrameFunction.exists_orthogonal_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:05:58.044931+00:00
-- url     : https://prove2.me/submissions/f6a6412d-6c8c-4180-9e2b-d99fa2afe466

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Theorems.hex_a2.hex_63.Thm_Gleason_inner_cross_left
public import Theorems.hex_33.hex_02.Thm_Gleason_inner_cross_right
public import Theorems.hex_21.hex_31.Thm_Gleason_norm_cross_of_orthonormal
public import Theorems.hex_39.hex_8f.Thm_Gleason_exists_unit_orthogonal_pair
public import Theorems.hex_36.hex_9c.Thm_Gleason_IsFrameFunction_four_point

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) {M m : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    (hm : ∀ δ : ℝ, 0 < δ → ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ f u < m + δ)
    {ξ : ℝ} {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) (hfs : M - ξ < f s) :
    ∃ t : EuclideanSpace ℝ (Fin 3), ‖t‖ = 1 ∧ ⟪s, t⟫_ℝ = 0 ∧ f t < m + ξ := by
  -- `δ` leaves room on both sides
  set δ : ℝ := (f s - (M - ξ)) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hsδ : M - ξ + δ < f s := by rw [hδ]; linarith
  obtain ⟨t', ht', hft'⟩ := hm δ hδpos
  -- a great circle through `s` and `t'`: its unit normal `w`
  obtain ⟨w, hw, hsw, ht'w⟩ := exists_unit_orthogonal_pair s t'
  -- `t ⟂ s` and `s' ⟂ t'` on that great circle
  refine ⟨cross s w, norm_cross_of_orthonormal hs hw hsw, inner_cross_left s w, ?_⟩
  have hcw : ⟪cross s w, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_cross_right s w
  have hs'w : ⟪cross t' w, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_cross_right t' w
  have h4 := hf.four_point hw hs (norm_cross_of_orthonormal hs hw hsw)
    (norm_cross_of_orthonormal ht' hw ht'w) ht' hsw hcw hs'w ht'w (inner_cross_left s w)
    (by rw [real_inner_comm]; exact inner_cross_left t' w)
  have hs'M := hM (cross t' w) (norm_cross_of_orthonormal ht' hw ht'w)
  linarith
end Gleason.IsFrameFunction
