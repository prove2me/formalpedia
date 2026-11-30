-- Prove2me | solution 1 for UpperTheory.KStar.Words.placeOf_letter_succ_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:12:50.333168+00:00
-- url     : https://prove2.me/submissions/7a37c4f5-8f64-4fea-8456-b9567a20db27

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Theorems.hex_91.hex_bb.Thm_UpperTheory_KStar_Words_placeOf_letter_eq_iff
import Theorems.hex_0f.hex_1b.Thm_UpperTheory_KStar_Words_pow_val_add
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Words
open Formalism.HC Formalism.FrobeniusOrbits
variable {φ : Frame}
namespace UpperTheory.KStar.Words
theorem _root_.solution (τ g : φ.GG) (h1 : g ≠ 1) (hc : g ≠ φ.cc) (i : ZMod (orderOf g)) :
    Frame.placeOf (τ * g ^ (i + 1).val) ≠ Frame.placeOf (τ * g ^ i.val) := by
  intro heq
  have hv := pow_val_add g i 1
  rw [Nat.cast_one] at hv
  rw [placeOf_letter_eq_iff, hv, pow_succ] at heq
  rcases heq with h | h
  · exact h1 (by simpa using h)
  · apply hc
    rw [mul_comm φ.cc] at h
    exact mul_left_cancel h
end UpperTheory.KStar.Words
