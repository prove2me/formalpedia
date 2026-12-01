-- Prove2me | solution 1 for P2M_GlobalTheory_T_tensHom__5f2b9a7a4ed6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T02:50:46.498758+00:00
-- url     : https://prove2.me/submissions/33faae92-dd2d-4e32-b947-d358765691cc

import Mathlib
import Definitions.hex_dd.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SnTens2
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_6b.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SnTens2Statement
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
theorem solution : TensHom := by
  first
  | exact GlobalTheory.CompanionTheory.ZuckTensHom.tensHom
  | exact @GlobalTheory.CompanionTheory.ZuckTensHom.tensHom
  | (apply GlobalTheory.CompanionTheory.ZuckTensHom.tensHom <;> first | assumption | infer_instance)
  | simpa using GlobalTheory.CompanionTheory.ZuckTensHom.tensHom
  | (intros; apply GlobalTheory.CompanionTheory.ZuckTensHom.tensHom <;> first | assumption | infer_instance)
  | (intros; simp_all [GlobalTheory.CompanionTheory.ZuckTensHom.tensHom])
