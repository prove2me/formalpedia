-- Prove2me | solution 1 for Formalism.AtG.height_h0_index_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:22:17.495363+00:00
-- url     : https://prove2.me/submissions/4e4d05e0-bdc4-499f-97bd-a2112d09ad87

import Definitions.hex_7b.hex_62.Def_Formalism_LocalToGlobal_ExponentGrids_ExplicitSizeInequalityIndexed
import Definitions.hex_d8.hex_f4.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_FrameHeightOfDualSlope
import Definitions.hex_0e.hex_8a.Def_Formalism_TowerValuationBounds_TowerValuationProofs_ValuationRatioIndex
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Theorems.hex_44.hex_3a.Thm_Formalism_AtG_grid_function_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw PlOver meanLog)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef muMinDef htMap dualLat dualFrame)
noncomputable section
open Formalism Formalism.AtG
namespace Formalism.AtG
theorem _root_.solution : PassageSizeIndexed := by
  intro K W κ _ _ _ _ _ _ _ _ _ _ D hD XE kap b' X' hXE hkap hX' R M Ψ T a dF EM hInf BF p2 bb
    hR hM hM0 hΨ hincl hEM hh hBF Sq m N dl S Se N0 rr zA zA' zT zTd gT ch dd hh' yy S0 cc ee qq
    B BN0 Bδ ha hdl hS hN0 hSe hrr hdd hddN hyy hcc hsq hHA hHT hHTd hBN00 hBN0 hBδ hsize
  have hg := gridHeightBoundIndexed K Sq m N dl S Se N0 rr zA zA' zT zTd gT ch dd hh' yy S0 cc ee qq B BN0 Bδ T
    hdl hS hN0 hSe hrr hdd hddN hyy hcc hsq hHA hHT hHTd hBN00 hBN0 hBδ
  have h := grid_function_bound K W κ D hD XE kap b' X' hXE hkap hX' R M Ψ T a (fun w => ∏ ij, rr w ij) dF EM hInf
    (gridBudgetIdx m N B BN0 Bδ S0 ee qq) BF hR hM hM0 hΨ hincl ha hEM hh hg hBF
  linarith
end Formalism.AtG
