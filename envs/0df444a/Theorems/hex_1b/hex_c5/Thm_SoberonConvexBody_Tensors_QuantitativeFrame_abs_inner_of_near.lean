-- Prove2me | Theorems.hex_1b.hex_c5.Thm_SoberonConvexBody_Tensors_QuantitativeFrame_abs_inner_of_near
-- name    : SoberonConvexBody.Tensors.QuantitativeFrame.abs_inner_of_near
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:10:08.384641+00:00
-- url     : https://prove2.me/theorems/1bc5fa26-ef69-59d7-8239-0b477a4c56bc
-- title:
--   Quantitative Frame: abs inner of near
-- statement:
--   The Quantitative Frame construction uses the abs inner of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/QuantitativeFrame.lean#L48-L59
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/QuantitativeFrame.lean#L48-L59

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame

theorem SoberonConvexBody.Tensors.QuantitativeFrame.abs_inner_of_near (u v w : E4) (delta a : Real)
    (hu : norm u = 1) (hiv : |inner Real u v| ≤ delta)
    (hn : norm (w-v) ≤ a) : |inner Real u w| ≤ delta+a := by sorry
