-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PointHeightFSAux_isSmoothHerm_fsOne_1ab2e6dd394a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:32:16.075842+00:00
-- url     : https://prove2.me/submissions/9243127e-6412-4f91-9f0a-248b3edb2897

import Mathlib
import Definitions.hex_76.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPointHeightFS
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_fe.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPointHeightFS
import Theorems.hex_84.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isSmoothMetric_fs_21e0570fe462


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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PointHeightFSAux
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PointHeightFSAux
theorem _root_.solution : IsSmoothHerm fsOne := by
  refine (ProjLine.isSmoothMetric_fs (J := Ix (Fin 1))).mono fun z hz h0 => ?_
  obtain ⟨i, hi⟩ := hz ()
  exact hi (congrFun h0 _)
end GroundTheory.Heights₂.Heights.HilbertSamuel.PointHeightFSAux
