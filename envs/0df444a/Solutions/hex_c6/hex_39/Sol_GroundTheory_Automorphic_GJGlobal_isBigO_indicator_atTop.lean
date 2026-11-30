-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.isBigO_indicator_atTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:37:53.189805+00:00
-- url     : https://prove2.me/submissions/c38672fa-60c9-4902-808b-08be4661a002

import Mathlib
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
variable {J J' : ℝ → ℂ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {A : Set ℝ} (hA : A ∈ atTop) {a : ℝ}
    (h : J =O[atTop] (· ^ (-a))) : A.indicator J =O[atTop] (· ^ (-a)) := by
  refine EventuallyEq.trans_isBigO ?_ h
  filter_upwards [hA] with t ht
  exact indicator_of_mem ht J
end GroundTheory.Automorphic.GJGlobal
