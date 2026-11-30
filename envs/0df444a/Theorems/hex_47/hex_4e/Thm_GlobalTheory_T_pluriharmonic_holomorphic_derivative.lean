-- Prove2me | Theorems.hex_47.hex_4e.Thm_GlobalTheory_T_pluriharmonic_holomorphic_derivative
-- name    : GlobalTheory.T.pluriharmonic_holomorphic_derivative
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:05.295747+00:00
-- url     : https://prove2.me/theorems/474e482a-8de6-4a59-8ff0-ced776469ca1
-- title:
--   T: pluriharmonic holomorphic derivative
-- statement:
--   The T construction uses the pluriharmonic holomorphic derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicHolomorphicDerivativeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PluriharmonicHolomorphicDerivativeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_df.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicHolomorphicDerivative
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_58.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicHolomorphicDerivativeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pluriharmonic_holomorphic_derivative : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : V → ℝ), ContDiff ℝ ∞ f → (∀ z a w : V, fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • a)) z w = fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • w)) z a) → ∀ a : V, Differentiable ℂ (fun z => ((fderiv ℝ f z a : ℝ) : ℂ) - Complex.I * ((fderiv ℝ f z (Complex.I • a) : ℝ) : ℂ)) := by sorry
