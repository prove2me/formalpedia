-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.esymmL_mul_altQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:02.032885+00:00
-- url     : https://prove2.me/submissions/e81ad1cc-f5e0-43b3-bccf-ff76792de91b

import Mathlib
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Theorems.hex_89.hex_1a.Thm_GroundTheory_Automorphic_Spherical_altQuot_sum
import Theorems.hex_e3.hex_06.Thm_GroundTheory_Automorphic_Spherical_altQuot_mul_of_symm
import Theorems.hex_9d.hex_c6.Thm_GroundTheory_Automorphic_Spherical_permAct_esymmL
import Theorems.hex_6f.hex_fc.Thm_GroundTheory_Automorphic_Spherical_esymmL_mul_monomial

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
theorem _root_.solution (r : ℕ) (l : Fin n → ℤ) (g : LaurentRing n) :
    esymmL n r * altQuot (monomial l * g) = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      altQuot (monomial (l + lamS S) * g) := by
  rw [← altQuot_mul_of_symm (permAct_esymmL r), ← mul_assoc, esymmL_mul_monomial, Finset.sum_mul,
    altQuot_sum]
end GroundTheory.Automorphic.Spherical
