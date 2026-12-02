-- Prove2me | Theorems.hex_37.hex_2d.Thm_SurrealSumMission_sum_ordinal_not_ordinal
-- name    : SurrealSumMission_sum_ordinal_not_ordinal
-- status  : Open
-- author  : @opfromthestart
-- created : 2026-12-01T20:16:18.843233+00:00
-- url     : https://prove2.me/theorems/372d530d-1462-524d-9a34-9067dc90acb0
-- title:
--   A sum of ordinal-valued terms need not be ordinal
-- statement:
--   Given any abstract ordinal predicate on $F$ containing the analogue of the family $\omega^n$, no summation operator preserves ordinals: some family of ordinal-valued terms has a sum that is not ordinal.
-- source:
--   Formalization derived from the SurrealSum Lean project and surgenclass.tex.

import Mathlib
import Mathlib.SetTheory.Ordinal.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
import Definitions.hex_54.hex_79.Def_SurrealSumMission_GeneticFunction
import Definitions.hex_04.hex_17.Def_SurrealSumMission_OrdinalLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem SurrealSumMission_sum_ordinal_not_ordinal
    (S : SurrealSumMission_SumOp F) :
    ∃ a : ℕ → F, (∀ n, SurrealSumMission_IsOrdinal F (a n)) ∧
      ¬ SurrealSumMission_IsOrdinal F (S.S a) := by sorry
