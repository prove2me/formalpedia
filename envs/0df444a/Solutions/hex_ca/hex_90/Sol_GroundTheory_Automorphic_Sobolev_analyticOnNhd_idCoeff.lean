-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.analyticOnNhd_idCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:44:35.071459+00:00
-- url     : https://prove2.me/submissions/9edc5897-f3ec-42c4-8c10-a1b989d6a8af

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
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (k : ℕ) (J : Fin k → Fin n) (s : Set 𝔼) :
    AnalyticOnNhd ℝ (idCoeff k J) s :=
  analyticOnNhd_const
end GroundTheory.Automorphic.Sobolev
