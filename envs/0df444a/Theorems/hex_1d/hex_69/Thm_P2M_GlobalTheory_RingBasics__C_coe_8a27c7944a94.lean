-- Prove2me | Theorems.hex_1d.hex_69.Thm_P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
-- name    : P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:52.14945+00:00
-- url     : https://prove2.me/theorems/1d69bae2-7120-5713-bda1-6c5515ddcb49
-- title:
--   P2 M Global Theory Ring Basics  C coe 8a27c7944a94: P2 M Global Theory Ring Basics  C coe 8a27c7944a94
-- statement:
--   The P2 M Global Theory Ring Basics  C coe 8a27c7944a94 construction uses the P2 M Global Theory Ring Basics  C coe 8a27c7944a94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingBasics.lean#L35-L37

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_9a.hex_57.Thm_P2M_FrobeniusComplexCoe_Bridge_RingBasics__C_coe_e56a5bd41671

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.RingBasics
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94 (g : Per.Gq p) (x : Per.Qb p) :
    Per.σC g (x : ℂ_[p]) = ((g x : Per.Qb p) : ℂ_[p]) := by sorry

alias «GlobalTheory».«RingBasics».«σC_coe» := P2M_GlobalTheory_RingBasics__C_coe_8a27c7944a94
