-- Prove2me | solution 1 for GlobalTheory.SchwartzWeakSeq.norm_iteratedFDeriv_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:06.343575+00:00
-- url     : https://prove2.me/submissions/4663373d-bd15-4014-97a5-f1444957124c

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open GlobalTheory.SchwartzWeakSeq
namespace GlobalTheory.SchwartzWeakSeq
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : SchwartzMap V ℂ) (n : ℕ) (x y : V) :
    ‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g y‖ ≤
      SchwartzMap.seminorm ℂ 0 (n + 1) g * ‖x - y‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n g) :=
    (g.smooth (n + 1)).differentiable_iteratedFDeriv (by norm_cast; omega)
  have hb : ∀ z ∈ (Set.univ : Set V),
      ‖fderiv ℝ (iteratedFDeriv ℝ n g) z‖ ≤ SchwartzMap.seminorm ℂ 0 (n + 1) g := by
    intro z _
    rw [norm_fderiv_iteratedFDeriv]
    exact g.norm_iteratedFDeriv_le_seminorm ℂ (n + 1) z
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) hb
    (Set.mem_univ y) (Set.mem_univ x)
end GlobalTheory.SchwartzWeakSeq
