-- Prove2me | solution 1 for GlobalTheory.FamilyFourier.ch_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:44:37.3202+00:00
-- url     : https://prove2.me/submissions/2d497bae-021a-4c5d-af20-73c31d0d511a

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.FamilyFourier
namespace GlobalTheory.FamilyFourier
theorem _root_.solution {g : ℕ} (n : Fin g → ℤ) (i : Fin g) : ch n (Pi.single i 1) = 1 := by
  classical
  have : ∑ j, (n j : ℂ) * (Pi.single i (1 : ℂ) : Fin g → ℂ) j = n i := by
    simp [Pi.single_apply]
  rw [ch, this, ← Complex.exp_int_mul_two_pi_mul_I (n i)]
  congr 1
  ring
end GlobalTheory.FamilyFourier
