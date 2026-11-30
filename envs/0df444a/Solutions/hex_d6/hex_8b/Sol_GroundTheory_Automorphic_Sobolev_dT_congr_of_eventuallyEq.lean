-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.dT_congr_of_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:21:33.443993+00:00
-- url     : https://prove2.me/submissions/4b074fda-9321-4e60-a7b3-db2ed1f1876d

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
theorem _root_.solution {f g : 𝔼 → ℂ} {x : 𝔼} (h : f =ᶠ[nhds x] g) {k : ℕ}
    (v : Fin k → 𝔼) : dT v f x = dT v g x := by
  rw [dT, dT, (h.iteratedFDeriv ℝ k).eq_of_nhds]
end GroundTheory.Automorphic.Sobolev
