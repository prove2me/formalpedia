-- Prove2me | Theorems.hex_30.hex_7f.Thm_GlobalTheory_FlatFibre_riem_flatOf
-- name    : GlobalTheory.FlatFibre.riem_flatOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:58.526232+00:00
-- url     : https://prove2.me/theorems/307f9f2a-4683-4b16-aca9-7157e9373f99
-- title:
--   Flat Fibre: riem flat Of
-- statement:
--   The Flat Fibre construction uses the riem flat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L103-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean#L103-L137

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatFibre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.FlatFibre.riem_flatOf (T : Matrix (Fin g) (Fin g) ℂ) (hT : T.IsSymm) (v w : Fin g → ℂ) :
    riem (flatOf T v) (flatOf T w) = -(herm T v w).im := by sorry
