-- Prove2me | solution 1 for GroundTheory.Automorphic.algebraNorm_quadraticAlgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:38:15.3194+00:00
-- url     : https://prove2.me/submissions/0d098bf5-fdcc-45dd-9a56-6a9552650491

import Mathlib
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module TensorProduct
variable {R : Type*} [CommRing R]
namespace GroundTheory.Automorphic
theorem _root_.solution (a : R) (z : QuadraticAlgebra R a 0) :
    Algebra.norm R z = z.re ^ 2 - a * z.im ^ 2 := by
  rw [Algebra.norm_apply]
  have : Algebra.lmul R (QuadraticAlgebra R a 0) z =
      DistribSMul.toLinearMap R (QuadraticAlgebra R a 0) z := LinearMap.ext fun w => rfl
  rw [this, QuadraticAlgebra.det_toLinearMap_eq_norm, QuadraticAlgebra.norm_def]
  ring
end GroundTheory.Automorphic
