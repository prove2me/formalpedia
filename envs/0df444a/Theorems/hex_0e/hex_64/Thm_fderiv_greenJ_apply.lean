-- Prove2me | Theorems.hex_0e.hex_64.Thm_fderiv_greenJ_apply
-- name    : fderiv_greenJ_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:09.957897+00:00
-- url     : https://prove2.me/theorems/0e6458c1-5551-5d14-97cf-9471f5a26e0a
-- title:
--   fderiv green J apply: fderiv green J apply
-- statement:
--   The fderiv green J apply construction uses the fderiv green J apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7659-L7671
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7659-L7671

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem fderiv_greenJ_apply {Ψ W : ℂ → ℝ} {z : ℂ} (hΨ : ContDiffAt ℝ 2 Ψ z)
    (hW : ContDiffAt ℝ 2 W z) (v : ℂ) :
    fderiv ℝ (greenJ Ψ W v) z v =
      Ψ z * fderiv ℝ (fderiv ℝ W) z v v - W z * fderiv ℝ (fderiv ℝ Ψ) z v v := by sorry
