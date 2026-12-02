-- Prove2me | solution 1 for Formalism.L2.G.Model.lo_locV_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:14:45.967061+00:00
-- url     : https://prove2.me/submissions/d77d2eb1-1830-417d-9c40-941a76ae323a

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_6d.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_LoBlockActComp
import Theorems.hex_34.hex_87.Thm_Formalism_L2_G_Model_lo_loc_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (x : Vsp G.Kf (G.P.lam0 v)) : je_locV G v A⁻¹ (je_locV G v A x) = x := Subtype.ext (lo_loc_inv G v A (x : Pol G v))
end Formalism.L2.G.Model
