-- Prove2me | Theorems.hex_24.hex_33.Thm_P2M_GlobalTheory_AdicMaps_eval__adicMap_780c4bc7405f
-- name    : P2M_GlobalTheory_AdicMaps_eval__adicMap_780c4bc7405f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:33:29.185045+00:00
-- url     : https://prove2.me/theorems/243361f8-c3c2-515f-8ec8-6d33ac7e5e8e
-- title:
--   P2 M Global Theory Adic Maps eval  adic Map 780c4bc7405f: P2 M Global Theory Adic Maps eval  adic Map 780c4bc7405f
-- statement:
--   The P2 M Global Theory Adic Maps eval  adic Map 780c4bc7405f construction uses the P2 M Global Theory Adic Maps eval  adic Map 780c4bc7405f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/AdicMaps.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/AdicMaps.lean#L43-L46

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Theorems.hex_bb.hex_e2.Thm_P2M_AdicEvaluationMap_Bridge_AdicMaps_eval__adicMap_4bf3ad6d8c57

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Formalism.Per
open GlobalTheory GlobalTheory.AdicMaps
open Formalism
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S]

theorem P2M_GlobalTheory_AdicMaps_eval__adicMap_780c4bc7405f (I : Ideal R) (J : Ideal S) (f : R →+* S) (hf : I ≤ J.comap f) (n : ℕ)
    (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (adicMap I J f hf x) = levMap I J f hf n (AdicCompletion.evalₐ I n x) := by sorry

alias «GlobalTheory».«AdicMaps».«evalₐ_adicMap» := P2M_GlobalTheory_AdicMaps_eval__adicMap_780c4bc7405f
