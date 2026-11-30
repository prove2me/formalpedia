-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_isProjFrame_sq_b150bf261de1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:07:29.350298+00:00
-- url     : https://prove2.me/submissions/aed57015-2139-42d7-a768-b67e19555ba9

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_9d.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseArith
import Theorems.hex_da.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_sq_injective_2147c46638d9
import Theorems.hex_e6.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_coordIdeal_sq_1a0289a8291a
import Theorems.hex_1a.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseArith_isIntegral_coord_4771ef9c85e1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
open Veronese
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
theorem _root_.solution (D : ℕ) : IsProjFrame (x D) (sq D) :=
  ⟨sq_injective D, coordIdeal_sq D, isIntegral_coord D⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseArith
