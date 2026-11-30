-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_isLittleO_natCast_pow_pow_5940cddaf965
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:46:19.943104+00:00
-- url     : https://prove2.me/submissions/33d34d2b-6613-4328-bbc1-5764d46b6fb3

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {p q : ℕ} (h : p < q) :
    (fun n : ℕ => (n : ℝ) ^ p) =o[atTop] fun n : ℕ => (n : ℝ) ^ q :=
  (isLittleO_pow_pow_atTop_of_lt h).comp_tendsto tendsto_natCast_atTop_atTop
end GroundTheory.Heights₂.Heights.HilbertSamuel
