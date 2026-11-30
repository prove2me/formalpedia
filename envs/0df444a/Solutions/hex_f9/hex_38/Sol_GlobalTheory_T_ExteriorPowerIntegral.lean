-- Prove2me | solution 1 for GlobalTheory.T.ExteriorPowerIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:17.949661+00:00
-- url     : https://prove2.me/submissions/687c7f3d-6f75-4b28-9233-6fcc79ee1335

import Mathlib
import Definitions.hex_5c.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExteriorPowerIntegral
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_8a.hex_51.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExteriorPowerIntegralStatement
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_46.hex_08.Thm_GlobalTheory_CompanionTheory_ZuckWedge_okWedge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : OKWedge := by
  first | exact @GlobalTheory.CompanionTheory.ZuckWedge.okWedge | exact GlobalTheory.CompanionTheory.ZuckWedge.okWedge | (intros; apply GlobalTheory.CompanionTheory.ZuckWedge.okWedge <;> assumption)
end _root_.GlobalTheory.T
