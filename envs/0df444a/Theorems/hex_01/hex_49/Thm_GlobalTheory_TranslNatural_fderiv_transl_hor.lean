-- Prove2me | Theorems.hex_01.hex_49.Thm_GlobalTheory_TranslNatural_fderiv_transl_hor
-- name    : GlobalTheory.TranslNatural.fderiv_transl_hor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:48:21.376281+00:00
-- url     : https://prove2.me/theorems/0149235b-3816-4fa9-98bf-3090b19f77d7
-- title:
--   Transl Natural: fderiv transl hor
-- statement:
--   The Transl Natural construction uses the fderiv transl hor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnCompPeriodTranslation.lean#L83-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnCompPeriodTranslation.lean#L83-L99

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TranslNatural.fderiv_transl_hor {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (x : Fl g) {P : Pt E g} (hP : P.1 ∈ B) (v : E) :
    fderiv ℝ (transl τ x) P (hor τ P v) = hor τ (transl τ x P) v := by sorry
