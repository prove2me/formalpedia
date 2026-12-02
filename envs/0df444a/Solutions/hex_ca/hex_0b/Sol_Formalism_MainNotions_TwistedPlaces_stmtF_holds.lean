-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.stmtF_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:30:59.20879+00:00
-- url     : https://prove2.me/submissions/2cb1782e-cb6a-4709-b0a1-8524806e4c96

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_0b.hex_9a.Thm_Formalism_MainNotions_TwistedPlaces_stmtU_holds
import Theorems.hex_f5.hex_40.Thm_Formalism_MainNotions_ExportFamilies_stmtF_of_stmtU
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : KudlaFamilyStatement Fm := stmtF_of_stmtU (stmtU_holds eps) Fm
end Formalism.MainNotions.TwistedPlaces
