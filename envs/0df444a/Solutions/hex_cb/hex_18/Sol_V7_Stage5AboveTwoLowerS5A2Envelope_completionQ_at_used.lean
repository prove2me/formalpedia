-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_at_used
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:02:28.70992+00:00
-- url     : https://prove2.me/submissions/83ddc334-bdf9-4b48-90c1-c66f10a5dd5e

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_43.hex_5f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionPerm_spec
import Theorems.hex_a9.hex_12.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionSign_at_used

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (x : Point d) (i : Fin T) :
    completionQ data₁ data₂ hdistinct₁ hdistinct₂ x (data₂.sigma i.val) =
      (data₁.xi i.val * data₂.xi i.val) * x (data₁.sigma i.val) := by
  unfold completionQ
  rw [completionSign_at_used data₁ data₂ hdistinct₂ i]
  have hp := completionPerm_spec data₁ data₂ hdistinct₁ hdistinct₂ i
  rw [← hp, Equiv.symm_apply_apply]
end V7.Stage5AboveTwoLowerS5A2Envelope
