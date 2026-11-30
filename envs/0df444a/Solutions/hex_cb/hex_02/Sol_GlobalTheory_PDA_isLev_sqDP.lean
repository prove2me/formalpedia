-- Prove2me | solution 1 for GlobalTheory.PDA.isLev_sqDP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:16:02.87345+00:00
-- url     : https://prove2.me/submissions/7632b4f0-227f-403a-aaf0-37fcbceecc15

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_a0.hex_a4.Thm_GlobalTheory_PDA_isLev_iff_prod
import Theorems.hex_26.hex_5a.Thm_GlobalTheory_Cris_ExpBij_exists_widePullback_of_iteratedLine
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
namespace GlobalTheory.PDA
theorem _root_.solution (h : J ^ 2 = 0) : IsLev (GlobalTheory.Cris.divided₂ h) 2 := by
  refine (isLev_iff_prod _ _).2 fun l ↦ ?_
  induction l with
  | nil => simp
  | cons p l ih =>
    intro hl hs
    simp only [List.map_cons, List.prod_cons, List.sum_cons] at hs ⊢
    have hl' : ∀ q ∈ l, q.2 ∈ J := fun q hq ↦ hl q (by simp [hq])
    have hp : p.2 ∈ J := hl p (by simp)
    rcases Nat.lt_trichotomy p.1 1 with h1 | h1 | h1
    · rw [ih hl' (by omega), mul_zero]
    · have hm := (GlobalTheory.Cris.ExpBij.exists_widePullback_of_iteratedLine (GlobalTheory.Cris.divided₂ h) l hl' (by omega)).1
      have := Ideal.mul_mem_mul ((GlobalTheory.Cris.divided₂ h).dpow_mem (n := p.1) (by omega) hp) hm
      rwa [← pow_two, h, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    · rw [GlobalTheory.Cris.squareZeroDividedPowers_dpow h h1, zero_mul]
end GlobalTheory.PDA
