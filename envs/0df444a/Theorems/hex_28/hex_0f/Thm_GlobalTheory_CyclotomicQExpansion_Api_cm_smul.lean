-- Prove2me | Theorems.hex_28.hex_0f.Thm_GlobalTheory_CyclotomicQExpansion_Api_cm_smul
-- name    : GlobalTheory.CyclotomicQExpansion.Api.cm_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:13.779298+00:00
-- url     : https://prove2.me/theorems/280f9fc7-6cda-42f9-8d50-81341ebe5892
-- title:
--   Api: cm smul
-- statement:
--   The Api construction uses the cm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L43-L44

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {R : Type*} [CommRing R]
open GlobalTheory.CyclotomicQExpansion.Api

theorem GlobalTheory.CyclotomicQExpansion.Api.cm_smul (c : ℚ → R) (t : R) (φ : HahnSeries ℚ R) : cm c (t • φ) = t • cm c φ := by sorry
