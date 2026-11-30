-- Prove2me | Theorems.hex_38.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_li
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.GenModel.li
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:22:09.134972+00:00
-- url     : https://prove2.me/theorems/38fba325-976b-4ec6-995e-c1602c70d0a0
-- title:
--   Gen Model: li
-- statement:
--   The Gen Model construction uses the li property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L192-L193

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.GenModel.li {v : Fin 2 → ℚ} (hv : v ≠ 0) : LinearIndependent ℚ ![v] := by sorry
