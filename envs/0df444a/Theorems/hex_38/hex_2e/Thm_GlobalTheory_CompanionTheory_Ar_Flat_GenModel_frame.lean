-- Prove2me | Theorems.hex_38.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.GenModel.frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:22:06.07649+00:00
-- url     : https://prove2.me/theorems/382e721f-ad61-5de3-8d65-926ce9f2e988
-- title:
--   Gen Model: frame
-- statement:
--   The Gen Model construction uses the frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L195-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L195-L196

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
open CptModel

theorem GlobalTheory.CompanionTheory.Ar.Flat.GenModel.frame {v : Fin 2 → ℚ} (hv : v ≠ 0) (x) : (line v).IsFrameAt ![v] x := by sorry
