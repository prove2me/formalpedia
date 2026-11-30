-- Prove2me | solution 1 for norm_opY_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:08:48.29284+00:00
-- url     : https://prove2.me/submissions/7fb80191-a0dc-40dc-b784-00f54a32be4d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem solution (k : ℝ) : ‖opY k‖ ≤ |k| := by
  have hS : ‖shift‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hA : ‖shiftAdj‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have h2 : ‖shiftAdj - shift‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have h1 : ‖(k : ℂ) / 2‖ = |k| / 2 := by simp
  unfold opY
  rw [norm_smul, h1]
  calc |k| / 2 * ‖shiftAdj - shift‖ ≤ |k| / 2 * 2 := by gcongr
    _ = |k| := by ring
