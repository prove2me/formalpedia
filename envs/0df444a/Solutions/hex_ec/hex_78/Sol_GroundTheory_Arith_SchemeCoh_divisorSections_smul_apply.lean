-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.divisorSections_smul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:17.784339+00:00
-- url     : https://prove2.me/submissions/0dabe8f4-fef0-432a-805c-5daf79f56342

import Mathlib
import Definitions.hex_0e.hex_4a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorLocal
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (D : WeilDivisor X) (V : X.Opens) (r : Γ(X, V))
    (f : divisorSections D V) (y : V) : (r • f).1 y = sectionValue V y r * f.1 y := rfl
end GroundTheory.Arith.SchemeCoh
