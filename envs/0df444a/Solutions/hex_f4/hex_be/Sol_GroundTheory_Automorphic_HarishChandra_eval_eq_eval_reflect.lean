-- Prove2me | solution 1 for GroundTheory.Automorphic.HarishChandra.eval_eq_eval_reflect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:16:13.860819+00:00
-- url     : https://prove2.me/submissions/dc145b09-a8a0-49ae-828c-4bc618820b23

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Theorems.hex_88.hex_5c.Thm_GroundTheory_Automorphic_HarishChandra_eval_eq_eval_reflect_of_nat
import Theorems.hex_a9.hex_a6.Thm_GroundTheory_Automorphic_HarishChandra_eval_aeval_reflect
import Theorems.hex_25.hex_a2.Thm_GroundTheory_Automorphic_HarishChandra_eq_of_eval_eq_of_sub_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}
variable {i j : Fin n}
namespace GroundTheory.Automorphic.HarishChandra
theorem _root_.solution (hij : (j : ℕ) = i + 1) {z : U n}
    (hz : z ∈ Subalgebra.center ℂ (U n)) (lam : Fin n → ℂ) :
    eval lam (hcProjLin z) =
      eval (lam + fun k => (lam i - lam j + 1) * rootAt (j, i) k) (hcProjLin z) := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hpR : hcProjLin z =
      aeval (fun k => X k + (X i - X j + 1) * C ((rootAt (j, i) k : ℤ) : ℂ)) (hcProjLin z) := by
    refine eq_of_eval_eq_of_sub_nat hne fun mu m hm => ?_
    rw [eval_aeval_reflect, hm]
    exact eval_eq_eval_reflect_of_nat hij hz mu m hm
  conv_lhs => rw [hpR]
  rw [eval_aeval_reflect]
end GroundTheory.Automorphic.HarishChandra
