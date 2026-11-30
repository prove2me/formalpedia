-- Prove2me | Theorems.hex_04.hex_ea.Thm_GlobalTheory_SgInf_WUnfold_mul_mem_GG_iff
-- name    : GlobalTheory.SgInf.WUnfold.mul_mem_GG_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:03:35.329541+00:00
-- url     : https://prove2.me/theorems/04ea809e-6264-5806-801d-08f03705b7ae
-- title:
--   WUnfold: mul mem GG iff
-- statement:
--   The WUnfold construction uses the mul mem GG iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetNotGG.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetNotGG.lean#L11-L19

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_a1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetNotGG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.WUnfold
variable {k r : ℕ}

theorem GlobalTheory.SgInf.WUnfold.mul_mem_GG_iff {s x : Mat k r} (hs : s ∈ GG k r) : s * x ∈ GG k r ↔ x ∈ GG k r := by sorry
