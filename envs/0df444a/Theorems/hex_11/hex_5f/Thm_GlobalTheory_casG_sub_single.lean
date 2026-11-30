-- Prove2me | Theorems.hex_11.hex_5f.Thm_GlobalTheory_casG_sub_single
-- name    : GlobalTheory.casG_sub_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:33:36.741985+00:00
-- url     : https://prove2.me/theorems/115fd15d-0d85-5438-9377-a15f81361700
-- title:
--   Global Theory: cas G sub single
-- statement:
--   The Global Theory construction uses the cas G sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitCasimirEigenvalueOnDualTensorSummand.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitCasimirEigenvalueOnDualTensorSummand.lean#L33-L43

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_48.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitCasimirEigenvalueOnDualTensorSummand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory

theorem GlobalTheory.casG_sub_single {n : ℕ} (mu : Fin n → ℝ) (s : Fin n) :
    casG (mu - Pi.single s 1) = casG mu - 2 * mu s + 1 := by sorry
