-- Prove2me | Theorems.hex_1f.hex_3b.Thm_SoberonConvexBody_NearIdentity_jacobian_pos
-- name    : SoberonConvexBody.NearIdentity.jacobian_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:03.610143+00:00
-- url     : https://prove2.me/theorems/1f3bcf72-40e7-5b45-a762-0fa792be32cc
-- title:
--   Near Identity: jacobian pos
-- statement:
--   The Near Identity construction uses the jacobian pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L125-L126
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L125-L126

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity

theorem SoberonConvexBody.NearIdentity.jacobian_pos (e : E4 ≃ₗ[Real] E4) : 0 < jacobian e := by sorry
