-- Prove2me | Theorems.hex_19.hex_17.Thm_GlobalTheory_residue_rankin_numeric
-- name    : GlobalTheory.residue_rankin_numeric
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:51:07.815888+00:00
-- url     : https://prove2.me/theorems/1917cd73-9421-58b6-9084-96b79666771c
-- title:
--   Global Theory: residue rankin numeric
-- statement:
--   The Global Theory construction uses the residue rankin numeric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DedekindZetaResidueLeSixteenLogRootDiscrPow.lean#L9-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DedekindZetaResidueLeSixteenLogRootDiscrPow.lean#L9-L46

import Mathlib
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_e1.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberMulRegulatorLeSqrtDiscrRpowStatement
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplexStatement
import Definitions.hex_c5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DedekindZetaResidueLeSixteenLogRootDiscrPow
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

theorem GlobalTheory.residue_rankin_numeric (x : ℝ) (hx : (3 / 2 : ℝ) ≤ x) (f : ℕ) :
    0 < Real.log x ∧
    (2 * Real.pi) ^ f * ((x ^ f) ^ (1 + 1 / Real.log x) *
      ((1 + 1 / Real.log x) / ((1 + 1 / Real.log x) - 1)) ^ (2 * f))
      ≤ (16 * Real.log x) ^ (2 * f) * x ^ f := by sorry
