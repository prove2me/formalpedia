-- Prove2me | solution 1 for Formalism.L2.Pj.CompSplitPfB.cspB_evR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:51:52.503132+00:00
-- url     : https://prove2.me/submissions/4532b49d-355f-4972-9e8f-768a40460a79

import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ec.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfA
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Theorems.hex_f6.hex_ee.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.CompSplitPfB
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (C : Set (Xo.XF c)) (hC : IsClopen C)
namespace Formalism.L2.Pj.CompSplitPfB
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S)
    (hy : FromTest (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) y) :
    evR Xo c (cspB_rule Xo c C hC) y = cspB_idem C hC y.x y.x_over := by
  unfold evR evalAt
  rw [dif_pos hy]
  first
  | exact cspB_idem_map C hC _ _ _ hy.choose_spec.choose_spec.choose_spec.1
  | exact cspB_idem_map C hC _ _ _ hy.choose_spec.choose_spec.choose_spec.1.1
end Formalism.L2.Pj.CompSplitPfB
