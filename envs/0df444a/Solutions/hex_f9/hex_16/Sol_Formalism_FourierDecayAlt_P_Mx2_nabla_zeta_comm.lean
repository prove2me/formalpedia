-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx2.nabla_zeta_comm
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T06:27:40.033225+00:00
-- url     : https://prove2.me/submissions/d2e64d52-c9f7-4a35-b72d-f315abb5e326

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Theorems.hex_41.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx2_eulerCoord
import Theorems.hex_32.hex_15.Thm_Formalism_FourierDecayAlt_P_Mx2_coord_ne
import Theorems.hex_c5.hex_4d.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_one
import Theorems.hex_cd.hex_11.Thm_Formalism_FourierDecayAlt_P_Mx2_nabE_fn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx2
variable {r : ℕ}
namespace Formalism.FourierDecayAlt.P.Mx2
theorem _root_.solution (a TT : ℝ) : nabE a TT * (zP : Pr r) = zP * nabE a TT + 1 := by
  rw [zP, nabE_fn, (eulerCoord r vz vz 0).1, (eulerCoord r vzb vzb 0).1, if_pos rfl, if_pos rfl,
    inv_mul_cancel₀ (coord_ne r _), inv_mul_cancel₀ (coord_ne r _), multiplierPair_one]
end Formalism.FourierDecayAlt.P.Mx2
