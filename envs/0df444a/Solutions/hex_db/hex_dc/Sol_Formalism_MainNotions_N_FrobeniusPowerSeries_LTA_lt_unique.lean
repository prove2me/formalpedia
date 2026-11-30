-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LTA.lt_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:41:54.914854+00:00
-- url     : https://prove2.me/submissions/5de513d7-ac4f-45db-9f93-584d9396e358

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Theorems.hex_f2.hex_9a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTA_constantCoeff_alg
import Theorems.hex_51.hex_1c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTA_exists_GL_latBasis_of_isSplitEquiv
import Theorems.hex_2b.hex_a4.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTA_exists_S
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
open PowerSeries
variable {O : Type*} [CommRing O]
variable [IsDomain O] [CharZero O]
private theorem coeff_X_pow_mul_eq_constantCoeff (n : ℕ) (f : O⟦X⟧) :
    coeff n (X ^ n * f) = constantCoeff f := by
  rw [mul_comm]
  simpa using PowerSeries.coeff_mul_X_pow f n 0
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
open PowerSeries
variable {O : Type*} [CommRing O]
variable [IsDomain O] [CharZero O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
theorem _root_.solution (l : ℕ) [hp : Fact l.Prime]
    (φ₀ γ γ' : O⟦X⟧ →ₐ[O] O⟦X⟧) (hφ₀ : φ₀ X = (1 + X) ^ l - 1)
    (hc : ∀ f, φ₀ (γ f) = γ (φ₀ f)) (hc' : ∀ f, φ₀ (γ' f) = γ' (φ₀ f))
    (h0 : constantCoeff (γ X) = 0) (h0' : constantCoeff (γ' X) = 0)
    (h1 : coeff 1 (γ X) = coeff 1 (γ' X)) :
    γ X = γ' X := by
  classical
  have key : ∀ γ₁ : O⟦X⟧ →ₐ[O] O⟦X⟧, (∀ f, φ₀ (γ₁ f) = γ₁ (φ₀ f)) →
      φ₀ (γ₁ X) = (1 + γ₁ X) ^ l - 1 := by
    intro γ₁ hγ
    rw [hγ, hφ₀]
    simp only [map_sub, map_pow, map_add, map_one]
  by_contra hne
  have hd : γ X - γ' X ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨S, hS, hSe⟩ := exists_S l (γ X) (γ' X) h0 h0'
  have hφd : φ₀ (γ X - γ' X) = S * (γ X - γ' X) := by
    rw [map_sub, key γ hc, key γ' hc']
    exact hSe
  have hex : ∃ m, coeff m (γ X - γ' X) ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hd (PowerSeries.ext fun m => by rw [hall m, map_zero])
  obtain ⟨n, hn, hmin⟩ : ∃ n, coeff n (γ X - γ' X) ≠ 0 ∧ ∀ m < n, coeff m (γ X - γ' X) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => by
      by_contra hcm
      exact Nat.find_min hex hm hcm⟩
  have hc0 : coeff 0 (γ X - γ' X) = 0 := by
    rw [map_sub]
    simp [h0, h0']
  have hc1 : coeff 1 (γ X - γ' X) = 0 := by
    rw [map_sub, h1, sub_self]
  have hn2 : 2 ≤ n := by
    by_contra hlt2
    push_neg at hlt2
    interval_cases n
    · exact hn hc0
    · exact hn hc1
  obtain ⟨u, hu⟩ := PowerSeries.X_pow_dvd_iff.mpr hmin
  have hu0 : constantCoeff u = coeff n (γ X - γ' X) := by
    rw [hu, coeff_X_pow_mul_eq_constantCoeff]
  obtain ⟨Q0, hQ0, hQe⟩ := exists_GL_latBasis_of_isSplitEquiv (O := O) l
  have hφX : φ₀ X = X * Q0 := by rw [hφ₀, hQe]
  have hcX : constantCoeff (φ₀ X) = 0 := by
    rw [hφX]
    simp
  have lhs : coeff n (φ₀ (γ X - γ' X)) = (l : O) ^ n * constantCoeff u := by
    rw [hu, map_mul, map_pow, hφX, mul_pow, mul_assoc, coeff_X_pow_mul_eq_constantCoeff, map_mul, map_pow,
      hQ0, constantCoeff_alg φ₀ hcX]
  have rhs : coeff n (S * (γ X - γ' X)) = (l : O) * constantCoeff u := by
    rw [hu, mul_left_comm, coeff_X_pow_mul_eq_constantCoeff, map_mul, hS]
  have heq : (l : O) ^ n * constantCoeff u = (l : O) * constantCoeff u := by
    rw [← lhs, ← rhs, hφd]
  have hcu : constantCoeff u ≠ 0 := by
    rw [hu0]
    exact hn
  have hpow : (l : O) ^ n = l := mul_right_cancel₀ hcu heq
  have hnat : l ^ n = l := by exact_mod_cast hpow
  have hl2 : 2 ≤ l := hp.out.two_le
  have hle : l ^ 2 ≤ l ^ n := Nat.pow_le_pow_right (by omega) hn2
  rw [hnat] at hle
  nlinarith
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
