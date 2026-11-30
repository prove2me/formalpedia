-- Prove2me | solution 1 for GlobalTheory.PDA.Model.not_isLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:18:50.479881+00:00
-- url     : https://prove2.me/submissions/c5a22eac-57fb-4655-ae4e-e7fa8e2b4e36

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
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
open DividedPowers Polynomial TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution [Nontrivial B] (Q : PDPoly B) (δ : DividedPowers J) (η : DividedPowers (Q.ext J))
    (h : Q.IsStd δ η) (N : ℕ) : ¬ IsLev η N := by
  intro hN
  have h1 : Q.e 1 ∈ Q.ext J := Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
  have : Q.e N ∈ fil η N := Ideal.subset_span ⟨[(N, Q.e 1)], by simpa using h1, by simp, by simp [h.var]⟩
  rw [hN] at this
  exact Q.e.ne_zero N this
end GlobalTheory.PDA.Model
