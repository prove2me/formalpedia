-- Prove2me | Theorems.hex_44.hex_71.Thm_PositivityTheory_UnitarySelfGeneration_tw_g_diff
-- name    : PositivityTheory.UnitarySelfGeneration.tw_g_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:33:01.760873+00:00
-- url     : https://prove2.me/theorems/4471ee71-1464-4d96-bd5d-93453b55ecca
-- title:
--   Unitary Self Generation: tw g diff
-- statement:
--   The Unitary Self Generation construction uses the tw g diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGDiff.lean#L32-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGDiff.lean#L32-L52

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

theorem PositivityTheory.UnitarySelfGeneration.tw_g_diff : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E), (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) → Ideal.span (Set.range fun x : 𝓞 E => x - bar x) = ⊤ := by sorry
