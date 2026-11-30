-- Prove2me | Theorems.hex_40.hex_79.Thm_DiskNice_green_first
-- name    : DiskNice.green_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:09:56.713472+00:00
-- url     : https://prove2.me/theorems/4079d851-54f3-51d7-8805-6caf537113a8
-- title:
--   Disk Nice: green first
-- statement:
--   **Green's first identity**, polarized.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8153-L8221
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8153-L8221

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}

theorem DiskNice.green_first (hw : DiskNice w) (hv : DiskNice v) :
    ∫ z in ball (0 : ℂ) 1, gradInner (fderiv ℝ w z) (fderiv ℝ v z) =
      -∫ z in ball (0 : ℂ) 1, w z * Laplacian.laplacian v z := by sorry
