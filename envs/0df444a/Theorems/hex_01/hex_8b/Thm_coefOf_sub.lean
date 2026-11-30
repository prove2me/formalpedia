-- Prove2me | Theorems.hex_01.hex_8b.Thm_coefOf_sub
-- name    : coefOf_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:30:29.243372+00:00
-- url     : https://prove2.me/theorems/018b42ef-108f-5c8a-8f73-f00459a2fcac
-- title:
--   coef Of sub: coef Of sub
-- statement:
--   The coef Of sub construction uses the coef Of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L355-L357
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L355-L357

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)

theorem coefOf_sub (d e : ℂ) : coefOf k d - coefOf k e = coefOf k (d - e) := by sorry
