-- Prove2me | Theorems.hex_20.hex_1f.Thm_P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:23:21.183174+00:00
-- url     : https://prove2.me/theorems/201fa463-99cd-4cb2-b514-bb49dffaa371
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr Is Exp mul 40f3e60cbb53: P2 M Fubini Study Chow Height Formula  Adr Is Exp mul 40f3e60cbb53
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr Is Exp mul 40f3e60cbb53 construction uses the P2 M Fubini Study Chow Height Formula  Adr Is Exp mul 40f3e60cbb53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/PreOfGens.lean#L39-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/PreOfGens.lean#L39-L73

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open PowerSeries Finset
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53 {f g : B⟦X⟧} (hf : IsExp f) (hg : IsExp g) : IsExp (f * g) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«IsExp».«mul» := P2M_FubiniStudyChowHeightFormula__Adr_IsExp_mul_40f3e60cbb53
