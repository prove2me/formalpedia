-- Prove2me | Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
-- name    : SoberonConvexBody.Walsh4.char_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:15.080981+00:00
-- url     : https://prove2.me/theorems/2a38c639-c506-5433-9236-4844a0b5b749
-- title:
--   Walsh4: char empty
-- statement:
--   The Walsh4 construction uses the char empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L37-L38
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L37-L38

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.char_empty (s : Pattern) : char ∅ s = 1 := by sorry
