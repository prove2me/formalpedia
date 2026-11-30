-- Prove2me | solution 1 for GlobalTheory.RowChoice.norm_ch_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:45:44.875191+00:00
-- url     : https://prove2.me/submissions/799ece69-69fc-420f-ad2b-61c5e7e0fdb8

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_47.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterUniformlyAwayFromOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RowChoice
namespace GlobalTheory.RowChoice
theorem _root_.solution {g : ℕ} (n : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g) :
    ‖ch n (fun j => τ k j)‖ = Real.exp (-(2 * π * ∑ j, (τ k j).im * (n j : ℝ))) := by
  rw [ch, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.re_sum, Complex.im_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
end GlobalTheory.RowChoice
