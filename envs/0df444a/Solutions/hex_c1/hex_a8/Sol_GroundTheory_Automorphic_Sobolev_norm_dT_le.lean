-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.norm_dT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:05:12.844012+00:00
-- url     : https://prove2.me/submissions/e75a2eee-944d-4351-b4c7-d8d379576621

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc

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
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (f : 𝔼 → ℂ) {k : ℕ} (v : Fin k → 𝔼) (x : 𝔼) :
    ‖dT v f x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ * ∏ l, ‖v l‖ :=
  (iteratedFDeriv ℝ k f x).le_opNorm v
end GroundTheory.Automorphic.Sobolev
