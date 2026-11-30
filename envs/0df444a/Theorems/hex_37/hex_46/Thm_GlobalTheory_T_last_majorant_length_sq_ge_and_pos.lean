-- Prove2me | Theorems.hex_37.hex_46.Thm_GlobalTheory_T_last_majorant_length_sq_ge_and_pos
-- name    : GlobalTheory.T.last_majorant_length_sq_ge_and_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:41:42.066888+00:00
-- url     : https://prove2.me/theorems/3746ac80-f567-5c25-987d-dec7b4311e6d
-- title:
--   T: last majorant length sq ge and pos
-- statement:
--   The T construction uses the last majorant length sq ge and pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LastMajorantLengthSqGeAndPosStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LastMajorantLengthSqGeAndPosStatement.lean#L14-L15

import Mathlib
import Definitions.hex_a0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LastMajorantLengthSqGeAndPos
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MomAllP
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_ac.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LastMajorantLengthSqGeAndPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp GlobalTheory.TypeAsm Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.last_majorant_length_sq_ge_and_pos : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), inWb k r z → 0 < Tz k r z → ∀ g ∈ GG k r, Tz k r z ≤ lenA k r z g (Fin.last r) ^ 2 ∧ ∀ a, 0 < lenA k r z g a ∧ lenA k r z g a = lA k r z g a := by sorry
