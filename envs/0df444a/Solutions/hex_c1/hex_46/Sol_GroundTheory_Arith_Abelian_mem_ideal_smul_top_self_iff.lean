-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.mem_ideal_smul_top_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:01:44.871854+00:00
-- url     : https://prove2.me/submissions/de2558ca-8afc-479c-be01-d879f62bed07

import Mathlib
import Definitions.hex_02.hex_58.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_CompleteIntegralClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (J : Ideal R) (a : R) :
    a ∈ (J • ⊤ : Submodule R R) ↔ a ∈ J := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
end GroundTheory.Arith.Abelian
