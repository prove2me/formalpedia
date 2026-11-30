-- Prove2me | Theorems.hex_1e.hex_da.Thm_GlobalTheory_T_normalFormRootMeasure_haar_unimodular
-- name    : GlobalTheory.T.normalFormRootMeasure_haar_unimodular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:28:14.014093+00:00
-- url     : https://prove2.me/theorems/1edad6bb-1f54-5503-a0b5-3346f7050ab6
-- title:
--   T: normal Form Root Measure haar unimodular
-- statement:
--   The T construction uses the normal Form Root Measure haar unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormRootMeasureHaarUnimodularStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormRootMeasureHaarUnimodularStatement.lean#L7-L8

import Mathlib
import Definitions.hex_95.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodular
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_61.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normalFormRootMeasure_haar_unimodular : ∀ (k r : ℕ) (γ : Mat k r) (s : ℝ) (μR : Measure (Mt k r)), 0 < s → NormR k r γ s μR → IsClosedSub k r (Rset k r γ) ∧ IsHaarOn (Rset k r γ) μR ∧ IsUnimod (Rset k r γ) μR ∧ NormR k r γ⁻¹ s (μR.map (conjM γ)) := by sorry
