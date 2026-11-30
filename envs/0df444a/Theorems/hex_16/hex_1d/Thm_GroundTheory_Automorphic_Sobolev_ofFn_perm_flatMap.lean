-- Prove2me | Theorems.hex_16.hex_1d.Thm_GroundTheory_Automorphic_Sobolev_ofFn_perm_flatMap
-- name    : GroundTheory.Automorphic.Sobolev.ofFn_perm_flatMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:11:08.751084+00:00
-- url     : https://prove2.me/theorems/161dd1ba-fd47-494f-aa16-c54b142afe9b
-- title:
--   Sobolev: of Fn perm flat Map
-- statement:
--   The Sobolev construction uses the of Fn perm flat Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L303-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraRegularity/TupleOp.lean#L303-L310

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

theorem GroundTheory.Automorphic.Sobolev.ofFn_perm_flatMap {k : ℕ} (J : Fin k → Fin n) :
    (List.ofFn J).Perm ((List.finRange n).flatMap fun i => List.replicate (tupleCount J i) i) := by sorry
