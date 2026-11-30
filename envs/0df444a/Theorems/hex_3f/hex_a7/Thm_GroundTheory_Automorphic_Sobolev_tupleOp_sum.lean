-- Prove2me | Theorems.hex_3f.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_tupleOp_sum
-- name    : GroundTheory.Automorphic.Sobolev.tupleOp_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:21:19.299131+00:00
-- url     : https://prove2.me/theorems/3fa71fb9-48a9-4b81-ae90-b31a70893823
-- title:
--   Sobolev: tuple Op sum
-- statement:
--   The Sobolev construction uses the tuple Op sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L43-L50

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

theorem GroundTheory.Automorphic.Sobolev.tupleOp_sum {ι : Type*} (s : Finset ι) (m : ℕ)
    (a : ι → (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ) (u : 𝔼 → ℂ) (x : 𝔼) :
    tupleOp m (∑ i ∈ s, a i) u x = ∑ i ∈ s, tupleOp m (a i) u x := by sorry
