-- Prove2me | Theorems.hex_45.hex_b7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RelativeDifferentValues_finite_different
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.finite_different
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:01:12.943523+00:00
-- url     : https://prove2.me/theorems/45b790b4-f7eb-47e9-aceb-4d795661d841
-- title:
--   Relative Different Values: finite different
-- statement:
--   The Relative Different Values construction uses the finite different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L69-L71

import Mathlib
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues

theorem GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.finite_different {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) :
    FiniteMultiplicity P.asIdeal (differentIdeal ℤ (𝓞 E)) := by sorry
