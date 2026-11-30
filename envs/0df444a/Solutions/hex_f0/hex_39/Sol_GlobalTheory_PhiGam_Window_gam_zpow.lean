-- Prove2me | solution 1 for GlobalTheory.PhiGam.Window.gam_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:40.614991+00:00
-- url     : https://prove2.me/submissions/aff7355e-f52a-46f8-bce9-fa6b108f14b9

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Theorems.hex_bd.hex_9f.Thm_GlobalTheory_PhiGam_Window_vv_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Window
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.Window
theorem _root_.solution {l : ℕ} (R : RingPG k l) (b : ℤ) :
    ∃ c : k⟦X⟧, R.γ (vv k ^ b) = vv k ^ b * (1 - (b : k⸨X⸩) * vv k + (c : k⸨X⸩) * vv k ^ 2) := by
  obtain ⟨κ, hκ, hγ⟩ := R.γ_v
  obtain ⟨c0, hc0⟩ : (PowerSeries.X : k⟦X⟧) ∣ κ - 1 := by
    rw [PowerSeries.X_dvd_iff]; simp [hκ]
  have hκ' : κ = 1 + PowerSeries.X * c0 := by rw [← hc0]; ring
  have hu : IsUnit (1 - κ * PowerSeries.X : k⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  obtain ⟨w', hw'⟩ := hu.exists_right_inv
  let ι : k⟦X⟧ →+* k⸨X⸩ := HahnSeries.ofPowerSeries ℤ k
  have hι : ∀ c : k⟦X⟧, (c : k⸨X⸩) = ι c := fun _ => rfl
  have hv : vv k = ι PowerSeries.X := vv_coe
  set w : k⸨X⸩ := 1 - (κ : k⸨X⸩) * vv k with hw
  have hw1 : w = 1 - vv k - ι c0 * vv k ^ 2 := by
    rw [hw, hι, hκ', hv]; simp only [map_add, map_mul, map_one]; ring
  have hww : w * ι w' = 1 := by
    have := congrArg ι hw'
    simp only [map_mul, map_sub, map_one] at this
    rw [hw, hv, hι]; exact this
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hww
  have hinv : w⁻¹ = ι w' := (eq_inv_of_mul_eq_one_right hww).symm
  have key : ∃ c : k⟦X⟧, w ^ b = 1 - (b : k⸨X⸩) * vv k + ι c * vv k ^ 2 := by
    induction b using Int.induction_on with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨(n : k⟦X⟧) - c0 + (n : k⟦X⟧) * c0 * PowerSeries.X + c * (1 - PowerSeries.X - c0 * PowerSeries.X ^ 2), ?_⟩
      rw [zpow_add_one₀ hw0, hc, hw1]
      simp only [map_add, map_sub, map_mul, map_one, map_pow, map_natCast, ← hv]
      push_cast
      ring
    | pred n ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨w' * (c + ((n : k⟦X⟧) + 1) + c0 + ((n : k⟦X⟧) + 1) * c0 * PowerSeries.X), ?_⟩
      rw [zpow_sub_one₀ hw0, hc, hinv]
      simp only [map_add, map_sub, map_mul, map_one, map_pow, map_natCast, ← hv]
      push_cast
      rw [hw1] at hww
      linear_combination (1 + ((n : k⸨X⸩) + 1) * vv k) * hww
  obtain ⟨c, hc⟩ := key
  exact ⟨c, by rw [map_zpow₀, hγ, mul_zpow, hc]⟩
end GlobalTheory.PhiGam.Window
