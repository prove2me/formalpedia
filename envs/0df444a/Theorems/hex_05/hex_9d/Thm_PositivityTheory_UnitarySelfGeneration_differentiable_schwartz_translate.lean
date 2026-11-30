-- Prove2me | Theorems.hex_05.hex_9d.Thm_PositivityTheory_UnitarySelfGeneration_differentiable_schwartz_translate
-- name    : PositivityTheory.UnitarySelfGeneration.differentiable_schwartz_translate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:43:27.491842+00:00
-- url     : https://prove2.me/theorems/059d5fa7-beff-462f-aa30-bcc4c4b12263
-- title:
--   Unitary Self Generation: differentiable schwartz translate
-- statement:
--   The Unitary Self Generation construction uses the differentiable schwartz translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGDiff.lean#L6-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGDiff.lean#L6-L30

import Mathlib
import Definitions.hex_f4.hex_8c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.differentiable_schwartz_translate {A B : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.Unramified A B]
    (σ : B →ₐ[A] B) (hσ : ∃ s, σ s ≠ s) : Ideal.span (Set.range fun x : B => x - σ x) = ⊤ := by sorry
