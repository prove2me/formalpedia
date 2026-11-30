-- Prove2me | Theorems.hex_25.hex_e0.Thm_GlobalTheory_SgInf_WUnfold_measurableSet_not_GG
-- name    : GlobalTheory.SgInf.WUnfold.measurableSet_not_GG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:22:29.374722+00:00
-- url     : https://prove2.me/theorems/25e05314-e14c-4ccf-883e-fa8572d97927
-- title:
--   WUnfold: measurable Set not GG
-- statement:
--   The WUnfold construction uses the measurable Set not GG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetNotGG.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetNotGG.lean#L25-L30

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

theorem GlobalTheory.SgInf.WUnfold.measurableSet_not_GG : MeasurableSet {x : Mt k r | Matrix.of x ∉ GG k r} := by sorry
