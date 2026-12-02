-- Prove2me | Theorems.hex_46.hex_51.Thm_SurrealSumMission_sum_neg
-- name    : SurrealSumMission_sum_neg
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:15:23.643678+00:00
-- url     : https://prove2.me/theorems/465195fe-0af2-5e38-b45e-415328e3beec
-- title:
--   The sum of a negated family
-- statement:
--   For every family $f$, the sum of the pointwise negation $-f$ is the negation of the sum: $S(-f)=-S(f)$.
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

theorem SurrealSumMission_sum_neg (S : SurrealSumMission_SumOp F) (f : ℕ → F) :
    S.S (fun n => - f n) = - S.S f := by sorry
