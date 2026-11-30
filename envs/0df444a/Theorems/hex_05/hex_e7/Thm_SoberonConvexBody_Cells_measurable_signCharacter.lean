-- Prove2me | Theorems.hex_05.hex_e7.Thm_SoberonConvexBody_Cells_measurable_signCharacter
-- name    : SoberonConvexBody.Cells.measurable_signCharacter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:08:44.431017+00:00
-- url     : https://prove2.me/theorems/05e7ecaf-8b80-5c36-8f04-ce484133761a
-- title:
--   Cells: measurable sign Character
-- statement:
--   The Cells construction uses the measurable sign Character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L34-L45
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L34-L45

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.Cells

theorem SoberonConvexBody.Cells.measurable_signCharacter (c : HyperplaneCfg) (I : Walsh4.Index) :
    Measurable (signCharacter c I) := by sorry
