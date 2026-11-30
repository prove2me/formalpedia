-- Prove2me | Theorems.hex_32.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_not_isCptGen_closed
-- name    : GlobalTheory.CompanionTheory.Ar.CptModel.not_isCptGen_closed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T11:59:03.837971+00:00
-- url     : https://prove2.me/theorems/3269c41e-6ed6-47a9-9323-c3351ea92a14
-- title:
--   Cpt Model: not is Cpt Gen closed
-- statement:
--   The Cpt Model construction uses the not is Cpt Gen closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/InjectiveOfIsCptGen.lean#L188-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/InjectiveOfIsCptGen.lean#L188-L190

import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CptModel
open AlgebraicGeometry CategoryTheory

theorem GlobalTheory.CompanionTheory.Ar.CptModel.not_isCptGen_closed : ¬ IsCptGen (pt (Int.castRingHom (ZMod 2))) := by sorry
