-- Prove2me | Theorems.hex_46.hex_e5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RelativeDifferentValues_multiplicity_span_pos
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.multiplicity_span_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:33.425052+00:00
-- url     : https://prove2.me/theorems/46e5ad6d-4545-4148-80c3-3be9d905f74d
-- title:
--   Relative Different Values: multiplicity span pos
-- statement:
--   The Relative Different Values construction uses the multiplicity span pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RelativeDifferentValues.lean#L77-L80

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.multiplicity_span_pos {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
    {p : ℕ} (h : (p : 𝓞 E) ∈ P.asIdeal) :
    0 < multiplicity P.asIdeal (Ideal.span {(p : 𝓞 E)}) := by sorry
