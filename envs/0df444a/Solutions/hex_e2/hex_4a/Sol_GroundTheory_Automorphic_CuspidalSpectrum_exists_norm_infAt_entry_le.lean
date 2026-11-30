-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_norm_infAt_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:49.531125+00:00
-- url     : https://prove2.me/submissions/0adedb9d-0ee9-41a8-9d02-e47edc454c71

import Mathlib
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Theorems.hex_9b.hex_13.Thm_GroundTheory_Automorphic_Reduction_continuous_infAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {S : Set (AdelicGLn.AdelicGL K n)} (hS : IsCompact S) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ g ∈ S, ∀ w : InfinitePlace K, ∀ i j : Fin n,
      ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ β := by
  have hc : Continuous fun g : AdelicGLn.AdelicGL K n =>
      ∑ w : InfinitePlace K, ∑ i : Fin n, ∑ j : Fin n,
        ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion) i j‖ := by
    refine continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_apply j).comp (continuous_apply i)).comp
      (Units.continuous_val.comp (continuous_infAt w))).norm
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun g hg w i j => ?_⟩
  have h1 := hC g hg
  rw [Real.norm_of_nonneg (by positivity)] at h1
  refine le_trans ?_ (h1.trans (le_max_left _ _))
  calc ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion) i j‖
      ≤ ∑ j' : Fin n, ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion) i j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion) i j'‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i' : Fin n, ∑ j' : Fin n, ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion) i' j'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin n,
          ‖(infAt w g : Matrix (Fin n) (Fin n) w.Completion) i' j'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    _ ≤ ∑ w' : InfinitePlace K, ∑ i' : Fin n, ∑ j' : Fin n,
          ‖(infAt w' g : Matrix (Fin n) (Fin n) w'.Completion) i' j'‖ :=
        Finset.single_le_sum (f := fun w' : InfinitePlace K => ∑ i' : Fin n, ∑ j' : Fin n,
          ‖(infAt w' g : Matrix (Fin n) (Fin n) w'.Completion) i' j'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ w)
end GroundTheory.Automorphic.CuspidalSpectrum
