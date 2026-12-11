-- Prove2me | Theorems.hex_37.hex_64.Thm_GlobalTheory_LocM_Cht_CompletedClosure_fieldSt
-- name    : GlobalTheory.LocM.Cht.CompletedClosure.fieldSt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:00:41.472045+00:00
-- url     : https://prove2.me/theorems/37645ee6-2d72-571d-8d0e-78e31829ee08
-- title:
--   Completed Closure: field St
-- statement:
--   The Completed Closure construction uses the field St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingIntO.lean#L135-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsDiscreteValuationRingIntO.lean#L135-L213

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_e6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEmbeddingCompleteAlgClosedFixedCarrier
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Cardinal
open Formalism.MainNotions.DIV.Cons (SCF intO BigT)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.CompletedClosure

theorem GlobalTheory.LocM.Cht.CompletedClosure.fieldSt : GlobalTheory.LocM.Cht.FieldSt := by sorry
