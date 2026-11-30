-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.WR.D.densOf3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T17:03:26.929993+00:00
-- url     : https://prove2.me/submissions/297f9196-7100-4f46-a63d-e64c9a024ed3

import Definitions.hex_fd.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_CardAddB
import Definitions.hex_81.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ContinuousEvX
import Definitions.hex_04.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ContinuousEvXI
import Definitions.hex_44.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_DerivF
import Definitions.hex_61.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_ContinuousCexpIp
import Definitions.hex_ee.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_DensOf3
import Theorems.hex_b7.hex_70.Thm_PositivityTheory_Rg_Sw_WR_D_algA
import Theorems.hex_b2.hex_e9.Thm_PositivityTheory_Rg_Sw_WR_D_dens_of
import Theorems.hex_46.hex_36.Thm_PositivityTheory_Rg_Sw_WR_D_derivF
import Theorems.hex_02.hex_28.Thm_PositivityTheory_Rg_Sw_WR_D_intG
import Theorems.hex_c6.hex_49.Thm_PositivityTheory_Rg_Sw_WR_D_mollId


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.WR PositivityTheory.Rg.Sw.WR.D
namespace PositivityTheory.Rg.Sw.WR.D
theorem _root_.solution : Gauss → ClsGain → Integr → Dens := dens_of algA intG derivF mollId
end PositivityTheory.Rg.Sw.WR.D
