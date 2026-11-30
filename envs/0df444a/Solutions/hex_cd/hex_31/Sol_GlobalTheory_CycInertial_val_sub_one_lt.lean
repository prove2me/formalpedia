-- Prove2me | solution 1 for GlobalTheory.CycInertial.val_sub_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:50:16.191859+00:00
-- url     : https://prove2.me/submissions/04c0167f-1dc0-4c2a-8767-34fbc6834641

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPrimePowAutomorphismInertialAtPrime
import Theorems.hex_1d.hex_8a.Thm_GlobalTheory_CycInertial_val_le_one
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CycInertial.coe_gen

set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField
open GlobalTheory GlobalTheory.CycInertial
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
namespace GlobalTheory.CycInertial
theorem _root_.solution (w : Valuation K Γ) {l k : ℕ} (hl : l.Prime) (hw : w (l : K) < 1)
    {z : K} (hz : z ^ (l ^ k) = 1) : w (z - 1) < 1 := by
  have hn : l ^ k ≠ 0 := pow_ne_zero _ hl.ne_zero
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hl (gen z - 1) 1 k
  have e := congrArg Subtype.val hr
  push_cast [coe_gen] at e
  have key : (z - 1) ^ (l ^ k) = -((l : K) * (z - 1) * (r : K)) := by
    linear_combination -e + hz
  have h₁ : w (z - 1) ≤ 1 := by simpa using val_le_one w hn hz (gen z - 1)
  have h₂ : w (r : K) ≤ 1 := val_le_one w hn hz r
  have h₃ : w (z - 1) ^ (l ^ k) < 1 := by
    rw [← map_pow, key, Valuation.map_neg, map_mul, map_mul]
    calc w (l : K) * w (z - 1) * w (r : K) ≤ w (l : K) * 1 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl h₁) h₂
      _ < 1 := by simpa using hw
  by_contra h
  push_neg at h
  exact absurd h₃ (not_lt.mpr (one_le_pow₀ h))
end GlobalTheory.CycInertial
