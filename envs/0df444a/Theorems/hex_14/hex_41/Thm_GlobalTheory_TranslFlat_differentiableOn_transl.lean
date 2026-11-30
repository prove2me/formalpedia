-- Prove2me | Theorems.hex_14.hex_41.Thm_GlobalTheory_TranslFlat_differentiableOn_transl
-- name    : GlobalTheory.TranslFlat.differentiableOn_transl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:47:52.137104+00:00
-- url     : https://prove2.me/theorems/1441ab95-f2fe-464b-8c5b-162b45df627a
-- title:
--   Transl Flat: differentiable On transl
-- statement:
--   The Transl Flat construction uses the differentiable On transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslationPreservesFlatForm.lean#L46-L54

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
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
open GlobalTheory GlobalTheory.TranslFlat
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.TranslFlat.differentiableOn_transl {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (x : Fl g) : DifferentiableOn ℂ (transl τ x) (cov B g) := by sorry
