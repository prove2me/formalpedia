-- Prove2me | Theorems.hex_00.hex_1b.Thm_CoverDenseAlt_span_le_of_mem
-- name    : CoverDenseAlt.span_le_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:42:47.573133+00:00
-- url     : https://prove2.me/theorems/001b8e55-e8a9-57f4-b0e1-d077b3c78d25
-- title:
--   Cover Dense Alt: span le of mem
-- statement:
--   The Cover Dense Alt construction uses the span le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L88-L90

import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]

theorem CoverDenseAlt.span_le_of_mem {R M ι : Type} [Ring R] [AddCommGroup M] [Module R M] {s : ι → M}
    {F : Submodule R M} (h : ∀ i, s i ∈ F) : Submodule.span R (Set.range s) ≤ F := by sorry
