-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.pr_succ_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:27:28.921864+00:00
-- url     : https://prove2.me/submissions/7a0e3750-caba-408d-966e-dea7c3755287

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Definitions.hex_a2.hex_76.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowProduct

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
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A]
variable {A}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (k : ℕ) (n : Fin (k + 2) → ℕ) (j : Fin (k + 1)) :
    pr A (k + 1) n j.succ =
      pullback.snd (toSpecBase A (n 0)) (mpStr A k (Fin.tail n)) ≫ pr A k (Fin.tail n) j := rfl
end GroundTheory.Arith.SchemeCoh.ProjSpace
