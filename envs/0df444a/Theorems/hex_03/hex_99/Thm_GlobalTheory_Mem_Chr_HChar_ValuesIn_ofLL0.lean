-- Prove2me | Theorems.hex_03.hex_99.Thm_GlobalTheory_Mem_Chr_HChar_ValuesIn_ofLL0
-- name    : GlobalTheory.Mem.Chr.HChar.ValuesIn.ofLL0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:05:16.113663+00:00
-- url     : https://prove2.me/theorems/0399b874-0714-53a3-9ac1-02822ddef065
-- title:
--   Values In: of LL0
-- statement:
--   The Values In construction uses the of LL0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L51-L54

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem GlobalTheory.Mem.Chr.HChar.ValuesIn.ofLL0 {D : D7} {χ : HChar D.host.E} {s : ℝ} (h : χ.ValuesIn s (embLL0 D)) :
    χ.ValuesIn s D.what₂.embLL := by sorry
