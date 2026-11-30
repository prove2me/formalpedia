-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_LimitData_example_limit_polynomial_hypothesis_d6864673c612
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:21.089399+00:00
-- url     : https://prove2.me/submissions/acd55c3b-a051-46d7-bfae-6f86ec1fc06e

import Mathlib
import Definitions.hex_f3.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_ExampleLimitPolynomialHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial Filter Topology
open scoped Classical
noncomputable section
open Shape
open EndData HostPrimes LimitData
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
namespace LimitData
theorem _root_.solution (B0 : ℕ) : LimitData.ex.LimitPolynomialHypothesis EndData.ex B0 :=
  ⟨⟨0, fun _ _ => by simp [LimitData.ex]⟩, fun _ => by simp [LimitData.ex, EndData.ex]⟩
end LimitData
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
