-- Prove2me | Theorems.hex_00.hex_72.Thm_preimage_add_ball_self
-- name    : preimage_add_ball_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:58:24.972052+00:00
-- url     : https://prove2.me/theorems/00720a6a-b5ed-58c1-b794-671ce43c7534
-- title:
--   preimage add ball self: preimage add ball self
-- statement:
--   The preimage add ball self construction uses the preimage add ball self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2987-L2988
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2987-L2988

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem preimage_add_ball_self (c : ℂ) (δ : ℝ) : (fun z => c + z) ⁻¹' ball c δ = ball 0 δ := by sorry
