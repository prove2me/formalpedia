-- Prove2me | solution 1 for GlobalTheory.norm_iteratedFDeriv_diag_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:25:42.136331+00:00
-- url     : https://prove2.me/submissions/38480647-0112-4faf-b00b-192ac4fa2bb3

import Mathlib
import Definitions.hex_ef.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorPartialSumDerivBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ} (f : ContinuousMultilinearMap ℝ (fun _ : Fin j => V) F)
    (a : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ a (fun y => f (fun _ => y)) x‖ ≤ (j.descFactorial a : ℝ) * ‖f‖ * ‖x‖ ^ (j - a) := by
  set L : V →L[ℝ] (Fin j → V) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ V) with hL
  have hLn : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_pi_le_of_le (fun _ => ContinuousLinearMap.norm_id_le) zero_le_one
  have hfun : (fun y => f (fun _ => y)) = (⇑f) ∘ ⇑L := rfl
  rw [hfun, L.iteratedFDeriv_comp_right (f.contDiff (n := ⊤)) x (by exact_mod_cast le_top)]
  have hLx : ‖L x‖ ≤ ‖x‖ := by
    have := L.le_opNorm x
    nlinarith [norm_nonneg x]
  calc ‖(iteratedFDeriv ℝ a (⇑f) (L x)).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖iteratedFDeriv ℝ a (⇑f) (L x)‖ * ∏ _i : Fin a, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ a (⇑f) (L x)‖ * 1 := by
        gcongr
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hLn)
    _ ≤ (j.descFactorial a : ℝ) * ‖f‖ * ‖L x‖ ^ (j - a) := by
        rw [mul_one]
        have := f.norm_iteratedFDeriv_le a (L x)
        simpa using this
    _ ≤ (j.descFactorial a : ℝ) * ‖f‖ * ‖x‖ ^ (j - a) := by
        gcongr
end GlobalTheory
