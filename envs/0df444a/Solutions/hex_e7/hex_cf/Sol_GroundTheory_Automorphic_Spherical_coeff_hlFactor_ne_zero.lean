-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.coeff_hlFactor_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:47:08.699025+00:00
-- url     : https://prove2.me/submissions/12e67c09-3840-476b-bb77-8c1b835c5a44

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Theorems.hex_f8.hex_2e.Thm_GroundTheory_Automorphic_Spherical_card_pairs_containing_le
import Theorems.hex_84.hex_64.Thm_GroundTheory_Automorphic_Spherical_coeff_prod_ne_zero
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans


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
theorem _root_.solution (t : ℂ) {ν : Fin n → ℤ} (hν : (hlFactor n t).coeff ν ≠ 0) (i : Fin n) :
    0 ≤ ν i ∧ ν i ≤ n - 1 := by
  have := coeff_prod_ne_zero t _ ν hν i
  refine ⟨this.1, this.2.trans ?_⟩
  have := card_pairs_containing_le i
  have hn : 0 < n := Fin.pos i
  omega
end GroundTheory.Automorphic.Spherical
