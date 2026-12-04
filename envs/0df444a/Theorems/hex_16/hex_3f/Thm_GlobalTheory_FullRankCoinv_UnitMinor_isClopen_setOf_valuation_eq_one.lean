-- Prove2me | Theorems.hex_16.hex_3f.Thm_GlobalTheory_FullRankCoinv_UnitMinor_isClopen_setOf_valuation_eq_one
-- name    : GlobalTheory.FullRankCoinv.UnitMinor.isClopen_setOf_valuation_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:05:07.997222+00:00
-- url     : https://prove2.me/theorems/163fd4be-3d1a-545c-91b7-7f70df892ea0
-- title:
--   Unit Minor: is Clopen set Of valuation eq one
-- statement:
--   The Unit Minor construction uses the is Clopen set Of valuation eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenUnitMinorSet.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenUnitMinorSet.lean#L11-L35

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_9a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenUnitMinorSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.UnitMinor

theorem GlobalTheory.FullRankCoinv.UnitMinor.isClopen_setOf_valuation_eq_one (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] : IsClopen {x : k | valuation k x = 1} := by sorry
