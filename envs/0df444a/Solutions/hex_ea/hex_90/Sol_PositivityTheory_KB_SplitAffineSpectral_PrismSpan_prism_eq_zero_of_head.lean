-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_eq_zero_of_head
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:49:37.198519+00:00
-- url     : https://prove2.me/submissions/657c553c-3ab7-4906-84a4-d0eb786d707e

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_71.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcCons
import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
import Theorems.hex_ad.hex_c9.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution (φ : Y → Y) : ∀ {n : ℕ} (F : (Fin (n + 2) → Y) → ℝ) (y : Fin (n + 1) → Y),
    (∀ z : Fin (n + 2) → Y, z 0 = y 0 → F z = 0) → prism φ F y = 0
  | 0, F, y, hF => by
    rw [prism_succ, hF _ (by simp)]; simp [prism]
  | n + 1, F, y, hF => by
    rw [prism_succ, hF _ (by simp)]
    rw [solution φ (n := n) (fun w => F (Fin.cons (y 0) w)) (Fin.tail y)
      (fun z _ => hF _ (by simp)), sub_zero]
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
