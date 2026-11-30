-- Prove2me | solution 1 for Formalism.L2.SG.PtCell.upU_bt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:36:58.846001+00:00
-- url     : https://prove2.me/submissions/2c6f24d2-3aec-4b83-bda9-5629cd7a2042

import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f4.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpUMul
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq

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
namespace Formalism.L2.SG.PtCell
theorem _root_.solution {U : Matrix (Fin N) (Fin N) K} (h : UpU U) : U.BlockTriangular id :=
  fun i j hij => (h i j).1 hij
end Formalism.L2.SG.PtCell
