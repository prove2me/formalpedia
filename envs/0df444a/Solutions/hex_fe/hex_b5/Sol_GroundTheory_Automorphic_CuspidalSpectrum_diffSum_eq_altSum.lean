-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.diffSum_eq_altSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:16.928152+00:00
-- url     : https://prove2.me/submissions/352a1f85-75c7-4c67-918d-a51c66a327ab

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_9d.hex_75.Thm_GroundTheory_Automorphic_altSum_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (ψ : AdelicGLn.AdelicGL K n → ℂ) (x : AdelicGLn.AdelicGL K n) {k : ℕ}
    (Y : Fin k → ArchMatrix K n) :
    diffSum ψ x Y = altSum k (fun Z => ψ (x * archExp Z)) Y 0 := by
  rw [altSum_eq_sum, diffSum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [zero_add, zsmul_eq_mul]
end GroundTheory.Automorphic.CuspidalSpectrum
