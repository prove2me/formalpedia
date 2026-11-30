-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_lineClass_d60d1bead5a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:41:52.761089+00:00
-- url     : https://prove2.me/submissions/a21546f8-d9cb-487b-b482-30943de6cf96

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_38.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotOfPower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (u : Idx d → ℚ) (p : Idx d) :
    pderiv p (lineClass d u) = C (-(u p)) := by
  classical
  simp only [lineClass, lamDotX, map_neg, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end GroundTheory.Heights₂.Heights.TheoremB
