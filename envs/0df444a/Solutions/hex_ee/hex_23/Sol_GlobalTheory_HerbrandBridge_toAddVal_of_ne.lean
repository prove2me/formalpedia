-- Prove2me | solution 1 for GlobalTheory.HerbrandBridge.toAddVal_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:06:53.397378+00:00
-- url     : https://prove2.me/submissions/e379cca8-6ab4-40ca-b4f2-fd54aa6524c4

import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Theorems.hex_24.hex_81.Thm_GlobalTheory_HerbrandBridge_toAddVal_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity Classical
noncomputable section
open GlobalTheory GlobalTheory.HerbrandBridge
variable {C : Type} [Field C]
namespace GlobalTheory.HerbrandBridge
theorem _root_.solution (w : Valuation C ℝ≥0) (ℓ : C) (h0 : 0 < w ℓ) (h1 : w ℓ < 1) {x : C}
    (hx : x ≠ 0) : toAddVal w ℓ h0 h1 x = ((GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.addVal w ℓ x : ℝ) : WithTop ℝ) := by
  rw [toAddVal_apply, if_neg hx]; rfl
end GlobalTheory.HerbrandBridge
