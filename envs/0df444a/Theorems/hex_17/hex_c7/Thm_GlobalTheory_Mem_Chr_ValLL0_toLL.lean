-- Prove2me | Theorems.hex_17.hex_c7.Thm_GlobalTheory_Mem_Chr_ValLL0_toLL
-- name    : GlobalTheory.Mem.Chr.ValLL0.toLL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:50:50.090776+00:00
-- url     : https://prove2.me/theorems/17c717eb-c1d2-5735-8eab-5df6fba9c4da
-- title:
--   Val LL0: to LL
-- statement:
--   The Val LL0 construction uses the to LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/TrueColumnChoicesHeckeCharReferenceEqOne.lean#L56-L57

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

theorem GlobalTheory.Mem.Chr.ValLL0.toLL {D : D7} {C : CharFrame D} (h : ValLL0 D C) : ValLL D C := by sorry
