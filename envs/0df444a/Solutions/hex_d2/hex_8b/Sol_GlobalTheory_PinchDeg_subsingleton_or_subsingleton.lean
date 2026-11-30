-- Prove2me | solution 1 for GlobalTheory.PinchDeg.subsingleton_or_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:34.922716+00:00
-- url     : https://prove2.me/submissions/f9a09c01-19dc-4c13-b104-f17ef259a587

import Mathlib
import Definitions.hex_e3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueFlatOverPullbackOfSubsingleton
import Theorems.hex_6e.hex_ca.Thm_GlobalTheory_PinchDeg_elem_of_isPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PinchDeg
namespace GlobalTheory.PinchDeg
theorem _root_.solution {P R₁ R₂ R₀ : CommRingCat.{0}} {f₁ : P ⟶ R₁} {f₂ : P ⟶ R₂}
    {g₁ : R₁ ⟶ R₀} {g₂ : R₂ ⟶ R₀} (hP : IsPullback f₁ f₂ g₁ g₂) [Subsingleton R₀]
    [IsLocalRing P] : Subsingleton R₁ ∨ Subsingleton R₂ := by
  obtain ⟨hinj, hex⟩ := elem_of_isPullback hP
  obtain ⟨e, he₁, he₂⟩ := hex 1 0 (Subsingleton.elim _ _)
  have hidem : e * e = e := hinj _ _ (by simp [he₁]) (by simp [he₂])
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
  · have h1 : e = 1 := by
      obtain ⟨u, rfl⟩ := hu
      simpa using congrArg (fun t ↦ t * (↑u⁻¹ : P)) hidem
    right
    rw [h1, map_one] at he₂
    exact subsingleton_of_zero_eq_one he₂.symm
  · have h0 : 1 - e = 1 := by
      have hid : (1 - e) * (1 - e) = 1 - e := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hidem, sub_self, sub_zero]
      obtain ⟨u, hu⟩ := hu
      rw [← hu] at hid ⊢
      simpa using congrArg (fun t ↦ t * (↑u⁻¹ : P)) hid
    have he : e = 0 := by
      have := congrArg (fun t ↦ 1 - t) h0
      simpa using this
    left
    rw [he, map_zero] at he₁
    exact subsingleton_of_zero_eq_one he₁
end GlobalTheory.PinchDeg
