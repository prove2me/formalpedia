-- Prove2me | Theorems.hex_03.hex_c8.Thm_closedBall_subset_ball_sub
-- name    : closedBall_subset_ball_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:55:15.317154+00:00
-- url     : https://prove2.me/theorems/03c805f5-6810-5e00-b52a-0f81c15a4365
-- title:
--   closed Ball subset ball sub: closed Ball subset ball sub
-- statement:
--   The closed Ball subset ball sub construction uses the closed Ball subset ball sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5246-L5252
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5246-L5252

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem closedBall_subset_ball_sub {ρ R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) :
    closedBall (0 : ℂ) ρ ⊆ ball w (R + ρ + 1) := by sorry
