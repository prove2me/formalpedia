-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.altQuot_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:11.892321+00:00
-- url     : https://prove2.me/submissions/15e14fed-8900-46a2-b1e5-4df227e05151

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_a5.hex_fc.Thm_GroundTheory_Automorphic_Spherical_altQuot_add
import Theorems.hex_b1.hex_f3.Thm_GroundTheory_Automorphic_Spherical_altQuot_smul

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
theorem _root_.solution (t : ℂ) (p q : LaurentRing n) :
    altQuot (p - t • q) = altQuot p - t • altQuot q := by
  rw [sub_eq_add_neg, ← neg_smul, altQuot_add, altQuot_smul, neg_smul, ← sub_eq_add_neg]
end GroundTheory.Automorphic.Spherical
