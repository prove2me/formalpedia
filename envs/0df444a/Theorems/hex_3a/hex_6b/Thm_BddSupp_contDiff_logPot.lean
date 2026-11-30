-- Prove2me | Theorems.hex_3a.hex_6b.Thm_BddSupp_contDiff_logPot
-- name    : BddSupp.contDiff_logPot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:55:43.631318+00:00
-- url     : https://prove2.me/theorems/3a6b2a06-259d-5faf-a0e8-86db72e721f0
-- title:
--   Bdd Supp: cont Diff log Pot
-- statement:
--   **The logarithmic potential of a bounded density is `C¹`.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5445-L5448
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5445-L5448

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}

theorem BddSupp.contDiff_logPot (hf : BddSupp f M ρ) : ContDiff ℝ 1 (logPot f) := by sorry
