-- Prove2me | Theorems.hex_05.hex_96.Thm_DiskNice_fderiv_add_of_mem
-- name    : DiskNice.fderiv_add_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:50.526783+00:00
-- url     : https://prove2.me/theorems/059621dc-cbe6-5f5c-9c53-7cbdd31e51fc
-- title:
--   Disk Nice: fderiv add of mem
-- statement:
--   The Disk Nice construction uses the fderiv add of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8145-L8150
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8145-L8150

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

theorem DiskNice.fderiv_add_of_mem (hw : DiskNice w) (hv : DiskNice v) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (c : ℝ) :
    fderiv ℝ (fun y => w y + c * v y) z = fderiv ℝ w z + c • fderiv ℝ v z := by sorry
