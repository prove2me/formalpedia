-- Prove2me | Theorems.hex_43.hex_13.Thm_fderiv_cutB_mul
-- name    : fderiv_cutB_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:16:57.746516+00:00
-- url     : https://prove2.me/theorems/4313de20-08d8-5925-8a19-f684b9404132
-- title:
--   fderiv cut B mul: fderiv cut B mul
-- statement:
--   The fderiv cut B mul construction uses the fderiv cut B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L276-L281
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L276-L281

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem fderiv_cutB_mul {w : ℂ → ℝ} (hw : DiskNice w) {t : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    fderiv ℝ (fun x => cutB t x * w x) z = cutB t z • fderiv ℝ w z + w z • fderiv ℝ (cutB t) z := by sorry
