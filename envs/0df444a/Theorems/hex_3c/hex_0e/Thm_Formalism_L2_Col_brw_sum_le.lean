-- Prove2me | Theorems.hex_3c.hex_0e.Thm_Formalism_L2_Col_brw_sum_le
-- name    : Formalism.L2.Col.brw_sum_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:15:54.398925+00:00
-- url     : https://prove2.me/theorems/3c0ec987-87b0-5a02-aca2-704972479d93
-- title:
--   Col: brw sum le
-- statement:
--   The Col construction uses the brw sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L24-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrwLastNeZero.lean#L24-L44

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
variable {κ : ℕ}

theorem Formalism.L2.Col.brw_sum_le (hκ : 1 ≤ κ) (f : Fin (κ + 1) → ℝ) (c : ℝ) (h : ∀ i, i ≠ 0 → i ≠ Fin.last κ → f i ≤ c) :
    ∑ i, f i ≤ f 0 + f (Fin.last κ) + ((κ : ℝ) - 1) * c := by sorry
