-- Prove2me | Theorems.hex_45.hex_a7.Thm_GlobalTheory_SchwartzHadamard_hasFDerivAt_integral
-- name    : GlobalTheory.SchwartzHadamard.hasFDerivAt_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:56:16.605498+00:00
-- url     : https://prove2.me/theorems/45a78db0-ae4c-57a1-9314-5dcc89d8e8b2
-- title:
--   Schwartz Hadamard: has FDeriv At integral
-- statement:
--   The Schwartz Hadamard construction uses the has FDeriv At integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationInvariantFunctionalRestrict.lean#L30-L44

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivRemCompLe
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.ArchSch
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
open GlobalTheory GlobalTheory.SchwartzHadamard
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem GlobalTheory.SchwartzHadamard.hasFDerivAt_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Y → E}
    (hF : ContDiff ℝ ∞ F) (x : Y) :
    HasFDerivAt (fun x => ∫ s in (0 : ℝ)..1, F (s, x)) (∫ s in (0 : ℝ)..1, dSnd F (s, x)) x := by sorry
