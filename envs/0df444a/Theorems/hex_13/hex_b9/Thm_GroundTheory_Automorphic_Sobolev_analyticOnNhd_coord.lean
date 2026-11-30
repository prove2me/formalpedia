-- Prove2me | Theorems.hex_13.hex_b9.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_coord
-- name    : GroundTheory.Automorphic.Sobolev.analyticOnNhd_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:18:27.289109+00:00
-- url     : https://prove2.me/theorems/13b9df5a-af6e-437f-8b2f-03ac52ab5b32
-- title:
--   Sobolev: analytic On Nhd coord
-- statement:
--   The Sobolev construction uses the analytic On Nhd coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L128-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L128-L134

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

theorem GroundTheory.Automorphic.Sobolev.analyticOnNhd_coord {Ω : Set 𝔼} {c : 𝔼 → 𝔼} (hc : AnalyticOnNhd ℝ c Ω) (j : Fin n) :
    AnalyticOnNhd ℝ (fun x => ((c x j : ℝ) : ℂ)) Ω := by sorry
