-- Prove2me | Theorems.hex_0f.hex_24.Thm_inner_projE0_self
-- name    : inner_projE0_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:34.65464+00:00
-- url     : https://prove2.me/theorems/0f240ffe-f23b-5b93-bc02-a401154c93c7
-- title:
--   inner proj E0 self: inner proj E0 self
-- statement:
--   The inner proj E0 self construction uses the inner proj E0 self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1228-L1232
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1228-L1232

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)

theorem inner_projE0_self (x : L2N) : ⟪x, projE0 x⟫_ℂ = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by sorry
