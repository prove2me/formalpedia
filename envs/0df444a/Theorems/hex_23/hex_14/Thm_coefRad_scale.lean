-- Prove2me | Theorems.hex_23.hex_14.Thm_coefRad_scale
-- name    : coefRad_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:50:14.137479+00:00
-- url     : https://prove2.me/theorems/23148d61-7ac0-5e55-8375-83f845da2ff6
-- title:
--   coef Rad scale: coef Rad scale
-- statement:
--   The coef Rad scale construction uses the coef Rad scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3535-L3538
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3535-L3538

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)

theorem coefRad_scale (s r : ℝ) :
    coefRad (fun z => G ((s : ℂ) * z)) k r = (s : ℂ) • coefRad G k (s * r) := by sorry
