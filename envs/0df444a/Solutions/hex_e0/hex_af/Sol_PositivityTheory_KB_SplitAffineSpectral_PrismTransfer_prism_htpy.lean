-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismTransfer.prism_htpy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:24.390179+00:00
-- url     : https://prove2.me/submissions/21f9a4cd-84d9-4a07-8ff5-6a1ecce5a241

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_66.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_TransferPrism
import Theorems.hex_1d.hex_07.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismTransfer_dc_cons
import Theorems.hex_16.hex_54.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismTransfer_dc_sub
import Theorems.hex_e5.hex_95.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismTransfer_prism_sub
import Theorems.hex_93.hex_4b.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismTransfer_prism_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismTransfer
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}
namespace PositivityTheory.KB.SplitAffineSpectral.PrismTransfer
theorem _root_.solution (φ : Y → Y) : ∀ (m : ℕ) (F : (Fin (m + 2) → Y) → ℝ) (x : Fin (m + 2) → Y),
    dc (prism φ m F) x + prism φ (m + 1) (dc F) x = F (φ ∘ x) - F x
  | 0, F, x => prism_base φ F x
  | m + 1, F, x => by
    obtain ⟨a, t, rfl⟩ : ∃ a t, x = Fin.cons a t := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    have ih := solution φ m (fun z => F (Fin.cons a z)) t
    rw [dc_cons]
    have hK : (fun z => prism φ (m + 1) F (Fin.cons a z)) =
        fun z => F (Fin.cons a (Fin.cons (φ a) (φ ∘ z))) - prism φ m (fun w => F (Fin.cons a w)) z := by
      funext z; simp only [prism, Fin.cons_zero, Fin.tail_cons, Fin.comp_cons]
    rw [hK, dc_sub]
    have h2 : prism φ (m + 2) (dc F) (Fin.cons a t) =
        dc F (Fin.cons a (φ ∘ Fin.cons a t)) - prism φ (m + 1) (fun z => dc F (Fin.cons a z)) t := by
      simp only [prism, Fin.cons_zero, Fin.tail_cons]
    rw [h2]
    have h3 : (fun z => dc F (Fin.cons a z)) = fun z => F z - dc (fun w => F (Fin.cons a w)) z := by
      funext z; exact dc_cons F a z
    rw [h3, prism_sub, Fin.comp_cons, dc_cons, dc_cons]
    have h4 : dc (fun z => F (Fin.cons a (Fin.cons (φ a) (φ ∘ z)))) t =
        dc (fun w => F (Fin.cons a (Fin.cons (φ a) w))) (φ ∘ t) := rfl
    rw [h4]
    linarith [ih]
end PositivityTheory.KB.SplitAffineSpectral.PrismTransfer
