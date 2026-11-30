-- Prove2me | solution 1 for Formalism.MainNotions.ExportFamilies.stmtF_of_stmtU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:39.22336+00:00
-- url     : https://prove2.me/submissions/66984ca6-7425-4a75-8ee3-e3928a268fbf

import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Theorems.hex_d3.hex_d1.Thm_Formalism_MainNotions_TwistedPlaces_stmtF_of_stmtU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ExportFamilies
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.ExportFamilies
theorem _root_.solution {eps : ℝ} (h : UniformExportStatement eps) (Fm : FamP eps) : KudlaFamilyStatement Fm := TwistedPlaces.stmtF_of_stmtU h Fm
end Formalism.MainNotions.ExportFamilies
