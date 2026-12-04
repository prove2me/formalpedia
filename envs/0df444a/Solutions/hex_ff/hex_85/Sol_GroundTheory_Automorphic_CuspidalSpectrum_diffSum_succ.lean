-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.diffSum_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:30:08.717657+00:00
-- url     : https://prove2.me/submissions/010549c5-7c87-413a-bf78-83baec9269e6

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_a9.hex_b9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archExp_add
import Theorems.hex_fe.hex_b5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_diffSum_eq_altSum
import Theorems.hex_08.hex_6a.Thm_GroundTheory_Automorphic_CuspidalSpectrum_commute_altPoint
import Theorems.hex_9d.hex_75.Thm_GroundTheory_Automorphic_altSum_eq_sum
import Theorems.hex_26.hex_41.Thm_GroundTheory_Automorphic_altSum_succ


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
    (Y : Fin (k + 1) → ArchMatrix K n) (hY : ∀ i j, Commute (Y i) (Y j)) :
    diffSum ψ x Y = diffSum ψ (x * archExp (Y 0)) (Fin.tail Y) - diffSum ψ x (Fin.tail Y) := by
  rw [diffSum_eq_altSum, altSum_succ, altSum_eq_sum, diffSum, diffSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hc : Commute (Y 0) (altPoint (Fin.tail Y) ε) :=
    commute_altPoint (fun i => hY 0 i.succ) ε
  rw [zero_add, zsmul_eq_mul, mul_sub, add_comm, archExp_add hc, mul_assoc]
end GroundTheory.Automorphic.CuspidalSpectrum
