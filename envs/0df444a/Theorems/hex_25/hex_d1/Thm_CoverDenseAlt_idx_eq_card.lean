-- Prove2me | Theorems.hex_25.hex_d1.Thm_CoverDenseAlt_idx_eq_card
-- name    : CoverDenseAlt.idx_eq_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:40:48.975907+00:00
-- url     : https://prove2.me/theorems/25d17416-1ba3-5143-a1ad-96de84c6039a
-- title:
--   Cover Dense Alt: idx eq card
-- statement:
--   The Cover Dense Alt construction uses the idx eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SpanLeOfMem.lean#L16-L16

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
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

theorem CoverDenseAlt.idx_eq_card (N F : Submodule R M) : idx N F = Nat.card (F ⧸ N.comap F.subtype) := by sorry
