-- Prove2me | Theorems.hex_01.hex_e4.Thm_GlobalTheory_RingIface_toC_alg
-- name    : GlobalTheory.RingIface.toC_alg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:23.375712+00:00
-- url     : https://prove2.me/theorems/01e43499-c758-5009-a2e6-de0d8a134173
-- title:
--   Ring Iface: to C alg
-- statement:
--   The Ring Iface construction uses the to C alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingIface.lean#L112-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/RingIface.lean#L112-L113

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Theorems.hex_4b.hex_36.Thm_CrisToComplexAlgebra_Bridge_toC_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RingIface
open Formalism Reformulated.AutPerF
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.RingIface.toC_alg : ∀ (l : ℕ) [Fact l.Prime] (a : Formalism.Per.OC l), Formalism.Per.toC l (algebraMap (Formalism.Per.OC l) (Localization.Away ((l : ℕ) : Formalism.Per.OC l)) a) = (a : ℂ_[l]) := by sorry
