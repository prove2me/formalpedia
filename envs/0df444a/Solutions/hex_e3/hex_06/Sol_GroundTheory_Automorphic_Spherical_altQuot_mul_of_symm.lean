-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.altQuot_mul_of_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:50:08.991131+00:00
-- url     : https://prove2.me/submissions/17fd014e-a06b-4aa0-b916-6655a945b1f3

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_fe.hex_b0.Thm_GroundTheory_Automorphic_Spherical_alternant_mul_altQuot
import Theorems.hex_61.hex_e7.Thm_GroundTheory_Automorphic_Spherical_altQuot_eq_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open AddMonoidAlgebra Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {q : LaurentRing n} (hq : ∀ σ, permAct σ q = q) (p : LaurentRing n) :
    altQuot (q * p) = q * altQuot p :=
  altQuot_eq_of_mul (by
    rw [antisymm_mul_of_symm hq, ← alternant_mul_altQuot p]
    ring)
end GroundTheory.Automorphic.Spherical
