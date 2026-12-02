-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedGraphImage_proof_2832c86759fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:24:16.989429+00:00
-- url     : https://prove2.me/submissions/a3e2281f-e4e2-4c91-8723-e2d0fe849adb

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_71.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartRankAdjoin
import Definitions.hex_68.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphImage
import Theorems.hex_2f.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphImage_image_eq_3460d293b2bc
import Theorems.hex_28.hex_34.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphImage_fibre_deg_6188fbd1e77c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open StackedGraphImage
namespace GroundTheory.Heights₂.Heights
namespace DualStackedGraphImage
theorem _root_.solution (hGr : GraphStatement) (hDim : FibreDimStatement) :
    DualStackedGraphImage.Statement := by
  intro K _ _ i F F' T _ _ b b' a hi hab
  exact ⟨image_eq hab, fun G J hJ => fibre_deg hGr hDim hi hab G J hJ⟩
end DualStackedGraphImage
end GroundTheory.Heights₂.Heights
