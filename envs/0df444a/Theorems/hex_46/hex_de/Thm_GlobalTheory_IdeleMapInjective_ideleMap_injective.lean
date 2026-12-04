-- Prove2me | Theorems.hex_46.hex_de.Thm_GlobalTheory_IdeleMapInjective_ideleMap_injective
-- name    : GlobalTheory.IdeleMapInjective.ideleMap_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:05:24.94061+00:00
-- url     : https://prove2.me/theorems/46de7369-9db3-5511-a23b-65e78c6a081a
-- title:
--   Idele Map Injective: idele Map injective
-- statement:
--   The Idele Map Injective construction uses the idele Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IdeleMapOfAlgebraMaximalRealSubfieldInjective.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IdeleMapOfAlgebraMaximalRealSubfieldInjective.lean#L15-L21

import Mathlib
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_d1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdeleMapOfAlgebraMaximalRealSubfieldInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.UnitaryHeckeBaseChange
open GlobalTheory GlobalTheory.IdeleMapInjective

theorem GlobalTheory.IdeleMapInjective.ideleMap_injective (E : Type) [Field E] [NumberField E] [IsCMField E] :
    Function.Injective (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.ideleMap (maximalRealSubfield E) E) := by sorry
