-- Prove2me | Theorems.hex_1d.hex_bd.Thm_continuousOn_greenJ
-- name    : continuousOn_greenJ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:26.545205+00:00
-- url     : https://prove2.me/theorems/1dbdd997-386f-56a7-90ff-2dda3674153d
-- title:
--   continuous On green J: continuous On green J
-- statement:
--   The continuous On green J construction uses the continuous On green J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7725-L7731
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7725-L7731

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem continuousOn_greenJ {O : Set ℂ} (hO : IsOpen O) {Ψ W : ℂ → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ O)
    (hW1 : ContDiffOn ℝ 1 W O) (v : ℂ) : ContinuousOn (greenJ Ψ W v) O := by sorry
