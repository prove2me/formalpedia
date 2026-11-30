-- Prove2me | Theorems.hex_2d.hex_6e.Thm_GlobalTheory_hermFam_form_smul_left
-- name    : GlobalTheory.hermFam_form_smul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:27:36.726346+00:00
-- url     : https://prove2.me/theorems/2d6eb67e-300c-46e5-9c0d-14fb1e67f101
-- title:
--   Global Theory: herm Fam form smul left
-- statement:
--   The Global Theory construction uses the herm Fam form smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetScaleVectors.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetScaleVectors.lean#L7-L10

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_92.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetScaleVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory

theorem GlobalTheory.hermFam_form_smul_left {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (h : HermFam K V) (σ : K →+* ℂ) (c : K) (x y : V) :
    h.form σ (c • x) y = starRingEnd ℂ (σ c) * h.form σ x y := by sorry
