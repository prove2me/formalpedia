-- Prove2me | Theorems.hex_09.hex_ad.Thm_GlobalTheory_pluriharmonic_dz_differentiable
-- name    : GlobalTheory.pluriharmonic_dz_differentiable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:34:11.743776+00:00
-- url     : https://prove2.me/theorems/09ada75b-acfa-515e-a46c-0f77fc00dd29
-- title:
--   Global Theory: pluriharmonic dz differentiable
-- statement:
--   The Global Theory construction uses the pluriharmonic dz differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicHolomorphicDerivative.lean#L8-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicHolomorphicDerivative.lean#L8-L60

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_df.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicHolomorphicDerivative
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
open GlobalTheory

theorem GlobalTheory.pluriharmonic_dz_differentiable : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℝ), ContDiff ℝ ∞ f →
    (∀ z a w : V, fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • a)) z w =
      fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • w)) z a) →
    ∀ a : V, Differentiable ℂ (fun z => ((fderiv ℝ f z a : ℝ) : ℂ) -
      Complex.I * ((fderiv ℝ f z (Complex.I • a) : ℝ) : ℂ)) := by sorry
