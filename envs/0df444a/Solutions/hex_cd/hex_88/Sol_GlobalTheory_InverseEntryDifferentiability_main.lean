-- Prove2me | solution 1 for GlobalTheory.InverseEntryDifferentiability.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:30.18837+00:00
-- url     : https://prove2.me/submissions/a9bc9aeb-f85b-49e1-923a-cf091d8f1a24

import Mathlib
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
import Theorems.hex_37.hex_9a.Thm_GlobalTheory_InverseEntryDifferentiability_inv_entry_differentiableAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InverseEntryDifferentiability
open Matrix
namespace GlobalTheory.InverseEntryDifferentiability
theorem _root_.solution : ∀ {F : Type} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℂ F] {n : Type}
    [inst_2 : Fintype n] [inst_3 : DecidableEq n] (f : F → Matrix n n ℂ) (x : F),
    (∀ (i j : n), DifferentiableAt ℂ (fun (y : F) ↦ f y i j) x) → IsUnit (f x) →
    ∀ (i j : n), DifferentiableAt ℂ (fun (y : F) ↦ (f y)⁻¹ i j) x := by
  intro F _ _ n _ _ f x hf hu i j
  exact inv_entry_differentiableAt f x hf hu i j
end GlobalTheory.InverseEntryDifferentiability
