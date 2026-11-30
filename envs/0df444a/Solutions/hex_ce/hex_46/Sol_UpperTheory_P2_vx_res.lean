-- Prove2me | solution 1 for UpperTheory.P2.vx_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:28.963043+00:00
-- url     : https://prove2.me/submissions/ebbaf723-6cf6-464b-bd14-6d5c74ad73de

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E E' : Spc} {p r : ℕ} {T V : Scheme.{0}}
namespace UpperTheory.P2
theorem _root_.solution {N : ℕ} (g : V ⟶ T) (x : Sx (Dv N) p T) (k) :
    vx (x.res g) k = (Um.map N g.appTop.hom).obj (vx x k) := rfl
end UpperTheory.P2
