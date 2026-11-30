-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Mx2.nabs_ggi
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:37:59.009047+00:00
-- url     : https://prove2.me/submissions/dcafcb68-9fd5-4e70-a3b0-6a07da95a50c

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
import Theorems.hex_32.hex_15.Thm_Formalism_FourierDecayAlt_P_Mx2_coord_ne
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_95.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_neg
import Theorems.hex_81.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_inv
import Theorems.hex_4f.hex_82.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_GG_z
import Theorems.hex_24.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_gg_zb
import Theorems.hex_24.hex_dd.Thm_Formalism_FourierDecayAlt_P_Mx2_gg_ne
import Theorems.hex_2d.hex_75.Thm_Formalism_FourierDecayAlt_P_Mx2_nabsE_fn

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
theorem _root_.solution (a TT : ℝ) : nabsE a TT * (ggiP TT : Pr r) = ggiP TT * nabsE a TT + zP * ggiP TT * ggiP TT := by
  rw [ggiP, nabsE_fn, euler_inv _ _ (gg_ne TT), euler_inv _ _ (gg_ne TT), euler_GG_z, euler_gg_zb, zP, multiplierPair_mul, multiplierPair_mul,
    sub_eq_add_neg, multiplierPair_neg]
  congr 2
  · field_simp [coord_ne r vzb]
  · field_simp [coord_ne r vz]
end Formalism.FourierDecayAlt.P.Mx2
