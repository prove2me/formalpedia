-- Prove2me | Theorems.hex_0d.hex_22.Thm_GroundTheory_Automorphic_Sobolev_mabs_tupleCount
-- name    : GroundTheory.Automorphic.Sobolev.mabs_tupleCount
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:51:13.998731+00:00
-- url     : https://prove2.me/theorems/0d223f23-172e-4284-b1da-8f90bb03b0e5
-- title:
--   Sobolev: mabs tuple Count
-- statement:
--   The Sobolev construction uses the mabs tuple Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L292-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L292-L296

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.mabs_tupleCount {k : ℕ} (J : Fin k → Fin n) : mabs (tupleCount J) = k := by sorry
