-- Prove2me | Theorems.hex_43.hex_da.Thm_bddSupp_of_continuous
-- name    : bddSupp_of_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:09.370585+00:00
-- url     : https://prove2.me/theorems/43da98ca-89ec-55c3-ab46-6ae7f06181fc
-- title:
--   bdd Supp of continuous: bdd Supp of continuous
-- statement:
--   Continuous compactly supported functions are bounded with bounded support.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5766-L5773
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5766-L5773

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem bddSupp_of_continuous {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ M ρ, BddSupp g M ρ := by sorry
