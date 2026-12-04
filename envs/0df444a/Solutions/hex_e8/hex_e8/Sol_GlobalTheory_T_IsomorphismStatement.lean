-- Prove2me | solution 1 for GlobalTheory.T.IsomorphismStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:06:00.733197+00:00
-- url     : https://prove2.me/submissions/2eb20517-bae2-4cb6-8652-1fdc7f6abddb

import Mathlib
import Definitions.hex_9c.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsomorphismStatement
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_5d.hex_64.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsomorphismStatementStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_cf.hex_b3.Thm_GlobalTheory_CompanionTheory_FactorIso_stIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : StIso := by
  first | exact @GlobalTheory.CompanionTheory.FactorIso.stIso | exact GlobalTheory.CompanionTheory.FactorIso.stIso | (intros; apply GlobalTheory.CompanionTheory.FactorIso.stIso <;> assumption)
end _root_.GlobalTheory.T
