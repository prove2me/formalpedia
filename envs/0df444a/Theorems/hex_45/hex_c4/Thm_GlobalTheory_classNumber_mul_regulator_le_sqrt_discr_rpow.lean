-- Prove2me | Theorems.hex_45.hex_c4.Thm_GlobalTheory_classNumber_mul_regulator_le_sqrt_discr_rpow
-- name    : GlobalTheory.classNumber_mul_regulator_le_sqrt_discr_rpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:16:37.751883+00:00
-- url     : https://prove2.me/theorems/45c46d42-ef6f-47f5-9c8e-5d88a8e7eb51
-- title:
--   Global Theory: class Number mul regulator le sqrt discr rpow
-- statement:
--   The Global Theory construction uses the class Number mul regulator le sqrt discr rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassNumberMulRegulatorLeSqrtDiscrRpow.lean#L17-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClassNumberMulRegulatorLeSqrtDiscrRpow.lean#L17-L67

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_88.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegulatorLeSumSmallIdealsInClassStatement
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumAbsNormRpowNegLeDedekindZetaBoundStatement
import Definitions.hex_00.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberMulRegulatorLeSqrtDiscrRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Finset
open GlobalTheory

theorem GlobalTheory.classNumber_mul_regulator_le_sqrt_discr_rpow :
    ∀ (K : Type) [Field K] [NumberField K], IsTotallyComplex K → ∀ s : ℝ, 1 < s →
      (classNumber K : ℝ) * Units.regulator K ≤
        Real.sqrt |(discr K : ℝ)| ^ s * (s / (s - 1)) ^ Module.finrank ℚ K := by sorry
