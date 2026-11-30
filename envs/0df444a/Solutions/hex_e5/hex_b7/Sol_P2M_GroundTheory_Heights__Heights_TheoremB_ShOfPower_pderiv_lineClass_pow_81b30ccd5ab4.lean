-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_pow_81b30ccd5ab4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:42:07.274489+00:00
-- url     : https://prove2.me/submissions/300f0764-4e3d-4ab7-a591-fd7a2f54b725

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_1a.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShOfPower
import Theorems.hex_7c.hex_03.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_ShOfPower_pderiv_lineClass_ababecfdf24f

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
namespace ShOfPower
theorem _root_.solution (d : IndexData) (u : Idx d → ℚ) (p : Idx d) :
    pderiv p (lineClass d u ^ (d.D + 1)) =
      C (-((d.D + 1 : ℕ) : ℚ) * u p) * lineClass d u ^ d.D := by
  rw [pderiv_pow, ShOfPower.pderiv_lineClass, Nat.add_sub_cancel]
  simp only [map_mul, map_neg, map_natCast]
  ring
end ShOfPower
end GroundTheory.Heights₂.Heights.TheoremB
