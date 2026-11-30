-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.constToQuot_app_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:43.710709+00:00
-- url     : https://prove2.me/submissions/c0989a2f-20ae-40c4-bae5-44fd6813e278

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_45.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHFlasque
import Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (V : X.Opens) (t : constSections V) (z : V) :
    ((constToQuot D).hom.app (op V) t).1 z = QuotientAddGroup.mk (t.1 z) := rfl
end GroundTheory.Arith.SchemeCoh
