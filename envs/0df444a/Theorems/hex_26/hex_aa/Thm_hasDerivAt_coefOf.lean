-- Prove2me | Theorems.hex_26.hex_aa.Thm_hasDerivAt_coefOf
-- name    : hasDerivAt_coefOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:10.237931+00:00
-- url     : https://prove2.me/theorems/26aa8225-de80-5cfc-9545-9f28f308310d
-- title:
--   has Deriv At coef Of: has Deriv At coef Of
-- statement:
--   The has Deriv At coef Of construction uses the has Deriv At coef Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L416-L424
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L416-L424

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

theorem hasDerivAt_coefOf {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => coefOf k (f y)) (coefOf k f') x := by sorry
