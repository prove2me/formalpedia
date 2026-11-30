-- Prove2me | solution 1 for Formalism.L2.SG.PtCell.pinv_pinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:25:53.194192+00:00
-- url     : https://prove2.me/submissions/98e74647-2c6a-407d-9a78-f355d765e79d

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f4.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpUMul
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Theorems.hex_35.hex_5d.Thm_Formalism_L2_SG_PtCell_pperm_pperm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PtCell
open Matrix
variable {K : Type*} [Field K] {N : ℕ}
open Formalism.MainNotions.S
namespace Formalism.L2.SG.PtCell
theorem _root_.solution (p : Point K N) (a : Fin N) : pinv p (pinv p a) = a := by
  apply Fin.ext
  exact pperm_pperm p.1 (fun b hb => (p.2.1 b hb).2) a.val (by rw [p.2.2]; exact a.isLt)
end Formalism.L2.SG.PtCell
