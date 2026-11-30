-- Prove2me | Theorems.hex_2e.hex_ac.Thm_P2M_GlobalTheory_T_classNumber_mul_regulator_le_sqrt_discr_rpow__d73eeb39e08d
-- name    : P2M_GlobalTheory_T_classNumber_mul_regulator_le_sqrt_discr_rpow__d73eeb39e08d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:33:20.722916+00:00
-- url     : https://prove2.me/theorems/2eacfb10-7dd2-4acb-a65a-f0fff900f652
-- title:
--   P2 M Global Theory T class Number mul regulator le sqrt discr rpow  d73eeb39e08d: P2 M Global Theory T class Number mul regulator le sqrt discr rpow  d73eeb39e08d
-- statement:
--   The P2 M Global Theory T class Number mul regulator le sqrt discr rpow  d73eeb39e08d construction uses the P2 M Global Theory T class Number mul regulator le sqrt discr rpow  d73eeb39e08d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassNumberMulRegulatorLeSqrtDiscrRpowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassNumberMulRegulatorLeSqrtDiscrRpowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_00.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberMulRegulatorLeSqrtDiscrRpow
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_e1.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberMulRegulatorLeSqrtDiscrRpowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_classNumber_mul_regulator_le_sqrt_discr_rpow__d73eeb39e08d : ∀ (K : Type) [Field K] [NumberField K], IsTotallyComplex K → ∀ s : ℝ, 1 < s → (classNumber K : ℝ) * Units.regulator K ≤ Real.sqrt |(discr K : ℝ)| ^ s * (s / (s - 1)) ^ Module.finrank ℚ K := by sorry

alias «GlobalTheory».«T».«classNumber_mul_regulator_le_sqrt_discr_rpow'» := P2M_GlobalTheory_T_classNumber_mul_regulator_le_sqrt_discr_rpow__d73eeb39e08d
