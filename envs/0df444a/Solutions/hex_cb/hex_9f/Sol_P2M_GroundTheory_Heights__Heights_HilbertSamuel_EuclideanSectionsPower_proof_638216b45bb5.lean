-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSectionsPower_proof_638216b45bb5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:42:05.90478+00:00
-- url     : https://prove2.me/submissions/d6f06308-a8c0-4f0b-8473-950c5f43143f

import Mathlib
import Definitions.hex_9c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSectionsPower
import Definitions.hex_9d.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsBisAlt
import Definitions.hex_ad.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEuclideanSectionsPower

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter MeasureTheory
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace EuclideanSectionsPower
theorem _root_.solution (hL : SectionL2Lattice.Statement) (hP : TensorPowerL2Degree.Statement) :
    EuclideanSectionsPower.Statement := by
  intro K _ ι _ Ω _ _ y D A P0 II hD hII har hb hA hc
  obtain ⟨μ, m, hμ, hcon, hZ, hm, hdeg⟩ := hP K ι Ω y D A P0 II hD hII har hb hA hc
  obtain ⟨r, φ, hinj, hdisc, hlat, hsup, hmul, hrank, hnorm⟩ :=
    hL K ι Ω y D A har hb hA.semipos.1.continuousOn μ hμ hcon hZ
  refine ⟨r, φ, hinj, hdisc, hlat, hsup, hmul, hrank, m, hm, fun ε hε => ?_⟩
  filter_upwards [hdeg ε hε] with q hq
  intro _ _
  exact hq (r (m * q)) (φ (m * q)) (hinj _) (hnorm _)
end EuclideanSectionsPower
end GroundTheory.Heights₂.Heights.HilbertSamuel
