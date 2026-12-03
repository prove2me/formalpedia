-- Prove2me | Theorems.hex_14.hex_a3.Thm_GlobalTheory_CrisMaps_frob_gal
-- name    : GlobalTheory.CrisMaps.frob_gal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:33:37.393271+00:00
-- url     : https://prove2.me/theorems/14a38c63-22fe-585b-a511-d675950dac68
-- title:
--   Cris Maps: frob gal
-- statement:
--   The Cris Maps construction uses the frob gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMaps.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMaps.lean#L33-L34

import Mathlib
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Definitions.hex_ec.hex_83.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_EvalLogAlgebraMap
import Definitions.hex_b2.hex_0c.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_FactorialMulTruncLog
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Theorems.hex_4b.hex_e1.Thm_FrobeniusGalois_Bridge_CrisMaps_frob_gal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CrisMaps.frob_gal (g : Per.Gq l) (x : Per.Acris l) : frob l (gal g x) = gal g (frob l x) := by sorry
