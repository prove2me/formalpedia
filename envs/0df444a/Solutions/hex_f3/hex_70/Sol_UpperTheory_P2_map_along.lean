-- Prove2me | solution 1 for UpperTheory.P2.map_along
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:47:24.459563+00:00
-- url     : https://prove2.me/submissions/56cf9140-3821-4333-80ac-996885536c01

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
theorem _root_.solution (f : E ⟶ E') (x : Sx E r T) (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk r) :
    (x.along θ).map f = (x.map f).along θ :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality θ.op) (op T)) x)
end UpperTheory.P2
