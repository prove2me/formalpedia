-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.evalAt_antisymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:33:53.738404+00:00
-- url     : https://prove2.me/submissions/83e4422b-078b-44f4-98cb-89597c9ae12a

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Theorems.hex_af.hex_ac.Thm_GroundTheory_Automorphic_Spherical_DomLE_antisymm
import Theorems.hex_28.hex_8b.Thm_GroundTheory_Automorphic_Spherical_evalAt_permAct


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
theorem _root_.solution (w : Fin n → ℂˣ) (p : LaurentRing n) :
    evalAt w (antisymm n p) = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * evalAt (w ∘ σ) p := by
  rw [antisymm_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, evalAt_permAct, zsmul_eq_mul]
end GroundTheory.Automorphic.Spherical
