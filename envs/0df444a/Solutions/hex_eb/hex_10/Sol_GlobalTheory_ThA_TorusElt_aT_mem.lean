-- Prove2me | solution 1 for GlobalTheory.ThA.TorusElt.aT_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:28:46.41595+00:00
-- url     : https://prove2.me/submissions/3abad065-0247-4fbb-93df-586eecda017a

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties
import Theorems.hex_9f.hex_ff.Thm_GlobalTheory_ThA_TorusElt_aT_eq
import Theorems.hex_48.hex_be.Thm_GlobalTheory_ThA_TorusElt_dg_mid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {α : ℂ}
private lemma star_dg_mul_dg_eq_one_of_Hpk_ne_zero (hα : α ≠ 0) (i j : Fin (2 * r + k + 1)) (h : Hpk k r i j ≠ 0) :
    star (dg k r α i) * dg k r α j = 1 := by
  have hs : star α ≠ 0 := star_ne_zero.mpr hα
  unfold Hpk at h
  split_ifs at h with h1 h2 h3
  · have hj1 : ¬ j.val < r := by omega
    have hj2 : ¬ j.val ≤ r + k := by omega
    have he : j.val - (r + k) = r - i.val := by omega
    unfold dg
    rw [if_pos h1.1, if_neg hj1, if_neg hj2, he, star_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ hs)
  · have hi1 : ¬ i.val < r := by omega
    have hi2 : ¬ i.val ≤ r + k := by omega
    have he : i.val - (r + k) = r - j.val := by omega
    unfold dg
    rw [if_neg hi1, if_neg hi2, if_pos h2.1, he, star_inv₀, star_pow, star_star]
    exact inv_mul_cancel₀ (pow_ne_zero _ hα)
  · obtain ⟨hr, hk, hij⟩ := h3
    rw [← hij, dg_mid i hr hk, star_one, one_mul]
  · obtain ⟨hr, hk, hij⟩ := h3
    rw [← hij, dg_mid i hr hk, star_one, one_mul]
  · exact absurd rfl h
end
end GlobalTheory.ThA.TorusElt
end

set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {α : ℂ}
namespace GlobalTheory.ThA.TorusElt
theorem _root_.solution (hα : α ≠ 0) : aT k r α ∈ B.GV k r := by
  show (aT k r α)ᴴ * Hpk k r * aT k r α = Hpk k r
  ext i j
  rw [aT_eq, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
  by_cases h0 : Hpk k r i j = 0
  · rw [h0, mul_zero, zero_mul]
  · rw [mul_comm (star (dg k r α i)) _, mul_assoc, star_dg_mul_dg_eq_one_of_Hpk_ne_zero hα i j h0, mul_one]
end GlobalTheory.ThA.TorusElt
