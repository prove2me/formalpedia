-- Prove2me | solution 1 for greenPotD_diff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:57.440919+00:00
-- url     : https://prove2.me/submissions/54d6569d-d24c-4875-ab3d-156081fe5644

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {h : ℂ → ℝ} (hh : MemLp h 2 (volume.restrict (ball (0 : ℂ) 1))) {w w₀ : ℂ} (hw : ‖w‖ ≤ 1)
    (hw₀ : ‖w₀‖ ≤ 1) :
    |greenPotD h w - greenPotD h w₀| ≤
      √(∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreen w₀ η) ^ 2) *
        √(∫ η in ball (0 : ℂ) 1, h η ^ 2) := by
  have e : greenPotD h w - greenPotD h w₀ =
      ∫ η in ball (0 : ℂ) 1, (diskGreen w η - diskGreen w₀ η) * h η := by
    unfold greenPotD
    rw [← integral_sub (integrable_diskGreen_mul hh hw) (integrable_diskGreen_mul hh hw₀)]
    congr 1; funext η; ring
  rw [e]
  exact abs_integral_mul_le_sqrt ((memLp_diskGreen hw).sub (memLp_diskGreen hw₀)) hh
