-- Prove2me | Theorems.hex_22.hex_cf.Thm_SoberonConvexBody_Cells_signCharacter_on_frame
-- name    : SoberonConvexBody.Cells.signCharacter_on_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:07:27.134048+00:00
-- url     : https://prove2.me/theorems/22cf71e5-4952-5036-aa5f-905e5c99cf94
-- title:
--   Cells: sign Character on frame
-- statement:
--   The Cells construction uses the sign Character on frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L59-L64
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameGeometry.lean#L59-L64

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

theorem SoberonConvexBody.Cells.signCharacter_on_frame (q : Fin 4 -> E4) (hq : Tensors.IsONFrame q)
    (I : Walsh4.Index) (u : SphereGeometry.UnitSphere) :
    signCharacter ⟨ q, fun _ => 0 ⟩ I
        (hq.toIsometry (u : E4)) = SphereGeometry.coordinateCharacter I u := by sorry
