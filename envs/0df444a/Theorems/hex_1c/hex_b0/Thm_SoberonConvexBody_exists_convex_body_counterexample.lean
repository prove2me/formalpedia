-- Prove2me | Theorems.hex_1c.hex_b0.Thm_SoberonConvexBody_exists_convex_body_counterexample
-- name    : SoberonConvexBody.exists_convex_body_counterexample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:14:03.726391+00:00
-- url     : https://prove2.me/theorems/1cb0dde7-5286-5353-8e06-6ec0dcf8472d
-- title:
--   Soberon Convex Body: exists convex body counterexample
-- statement:
--   Convex-body consequence of Soberon's tensor obstruction, stated for
--   literal equality of the sixteen cell volumes.  The body used in this theorem
--   is the Wulff body `supportBody tau eps`, hence convex by construction.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Main.lean#L79-L135
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Main.lean#L79-L135

import Mathlib
import Definitions.hex_5d.hex_21.Def_SoberonConvexBody_SupportExpansion
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_30.hex_c9.Def_SoberonConvexBody_Main
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory

theorem SoberonConvexBody.exists_convex_body_counterexample :
    ∃ K : ConvexBody E4,
      (interior (K : Set E4)).Nonempty ∧ NoEquipartition (K : Set E4) := by sorry
