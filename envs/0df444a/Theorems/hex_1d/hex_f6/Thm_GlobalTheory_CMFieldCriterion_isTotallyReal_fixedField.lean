-- Prove2me | Theorems.hex_1d.hex_f6.Thm_GlobalTheory_CMFieldCriterion_isTotallyReal_fixedField
-- name    : GlobalTheory.CMFieldCriterion.isTotallyReal_fixedField
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:50.573884+00:00
-- url     : https://prove2.me/theorems/1df6b8b1-0fd4-4277-abd1-29a1af2d9f0f
-- title:
--   CMField Criterion: is Totally Real fixed Field
-- statement:
--   The CMField Criterion construction uses the is Totally Real fixed Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsCMFieldOfForallIsConj.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsCMFieldOfForallIsConj.lean#L7-L21

import Mathlib
import Definitions.hex_8b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsCMFieldOfForallIsConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.ComplexEmbedding
open GlobalTheory GlobalTheory.CMFieldCriterion

theorem GlobalTheory.CMFieldCriterion.isTotallyReal_fixedField (K : Type) [Field K] [NumberField K] {σ : Gal(K/ℚ)}
    (hσ : ∀ φ : K →+* ℂ, IsConj φ σ) :
    IsTotallyReal (IntermediateField.fixedField (Subgroup.zpowers σ)) := by sorry
