-- Prove2me | solution 2 for P2M_GlobalTheory_T_tensHom__5f2b9a7a4ed6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:20:11.569274+00:00
-- url     : https://prove2.me/submissions/ae5ff161-b01b-4c31-a1a2-311698d86a2d

import Mathlib
import Definitions.hex_dd.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SnTens2
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_6b.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SnTens2Statement
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_d6.hex_ae.Thm_GlobalTheory_CompanionTheory_ZuckTensHom_tensHom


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
theorem _root_.solution : TensHom := by
  first | exact @GlobalTheory.CompanionTheory.ZuckTensHom.tensHom | exact GlobalTheory.CompanionTheory.ZuckTensHom.tensHom | (intros; apply GlobalTheory.CompanionTheory.ZuckTensHom.tensHom <;> assumption)
end _root_.GlobalTheory.T
