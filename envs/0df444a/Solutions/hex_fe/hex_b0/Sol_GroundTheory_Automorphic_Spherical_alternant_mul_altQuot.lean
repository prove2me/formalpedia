-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.alternant_mul_altQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:32:24.538302+00:00
-- url     : https://prove2.me/submissions/4083d040-57a6-4298-9a45-1310fb1877ac

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_af.hex_ac.Thm_GroundTheory_Automorphic_Spherical_DomLE_antisymm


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
theorem _root_.solution (p : LaurentRing n) :
    alternant (staircase n) * altQuot p = antisymm n p :=
  (exists_antisymm_eq_mul p).choose_spec.symm
end GroundTheory.Automorphic.Spherical
