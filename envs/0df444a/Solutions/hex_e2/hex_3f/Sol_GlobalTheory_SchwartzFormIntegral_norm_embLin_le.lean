-- Prove2me | solution 1 for GlobalTheory.SchwartzFormIntegral.norm_embLin_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:06.109639+00:00
-- url     : https://prove2.me/submissions/addb76b0-ae8e-454f-8d29-ee4e24e3ecd2

import Mathlib
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwartzFormIntegral
open scoped BoundedContinuousFunction
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
namespace GlobalTheory.SchwartzFormIntegral
theorem _root_.solution (N : ℕ) (φ : SchwartzMap D ℂ) :
    ‖embLin N φ‖ ≤ ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
      SchwartzMap.seminorm ℂ m n φ := by
  have h0 : ∀ m n, 0 ≤ SchwartzMap.seminorm ℂ m n φ := fun m n => apply_nonneg _ _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun n => ?_
  refine (norm_weightedDeriv_le m n φ).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h0 i j)
    (Finset.mem_range.2 m.2))
  exact Finset.single_le_sum (fun j _ => h0 _ j) (Finset.mem_range.2 n.2)
end GlobalTheory.SchwartzFormIntegral
