-- Prove2me | Theorems.hex_43.hex_14.Thm_SteklovTriangles_int_cos_sq
-- name    : SteklovTriangles.int_cos_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T20:58:07.365101+00:00
-- url     : https://prove2.me/theorems/4314a3fc-c058-4a42-9c95-6d2791166125
-- title:
--   Steklov Triangles: int cos sq
-- statement:
--   The Steklov Triangles construction uses the int cos sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jasondavies/steklov-triangles/blob/9bdb5c5f9e03c02b363058e72eb95d19b5853e36/SteklovTriangles/CosBound.lean#L51-L69
-- source:
--   https://github.com/jasondavies/steklov-triangles/blob/9bdb5c5f9e03c02b363058e72eb95d19b5853e36/SteklovTriangles/CosBound.lean#L51-L69

import Mathlib
import Definitions.hex_bc.hex_80.Def_SteklovTriangles_CosBound
set_option autoImplicit false
open SteklovTriangles
open Real intervalIntegral

theorem SteklovTriangles.int_cos_sq (p : ℝ) :
    ∫ x in (0:ℝ)..p, cos (π * x) ^ 2 = p / 2 + sin (2 * π * p) / (4 * π) := by sorry
