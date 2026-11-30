-- Prove2me | solution 1 for Formalism.ExponentWindows.E.lemma_C_full_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:43:33.170267+00:00
-- url     : https://prove2.me/submissions/fe8371f7-f3bd-4d61-aaf5-4c53d1ea18b8

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Theorems.hex_bd.hex_dd.Thm_Formalism_ExponentWindows_E_LC_lift_of_forms
import Theorems.hex_54.hex_21.Thm_Formalism_ExponentWindows_E_LC_core
import Theorems.hex_42.hex_b1.Thm_Formalism_ExponentWindows_E_LC_shape_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
namespace Formalism.ExponentWindows.E
theorem _root_.solution : LemmaCFull := by
  intro hVal O _ _ _ ϖ hϖ B e he hℓe n V₁ V₂ _ _ _ _ L₁ L₂ h c ell Λ r₁ r₂ S₁ S₂ m H b kind U₁ U₂
    g sig rr a₀ _ hsh hset hRD₁ hRD₂ hPa₁ hPa₂ hP3₁ hP3₂ hP4a₁ hP4a₂ hBr₁ hBr₂ hFl hMap hP4d
    s₀ s₁ h01 hs₁ hk1 hk0 hthin hC hA hB1 hB0
  have hs₀ : s₀ < ell := h01.trans hs₁
  obtain ⟨E, u, hE1, hE2, hE3, hE4, hu, hpE⟩ := LC.shape_ext B ell hset.1 hsh
  refine LC.lift_of_forms ϖ hϖ (U₁ s₁) (U₂ s₁) (hset.2.2.2.1 s₁ hs₁) m.prL hC _ ?_
  intro v hv lam hlam a ha
  have hc := LC.core ϖ hϖ m H b kind U₁ U₂ g sig rr hset hRD₁ hRD₂ hPa₁ hPa₂ hP3₁ hP3₂ hP4a₁ hP4a₂
    hBr₁ hBr₂ hFl hMap hP4d s₀ s₁ hs₁ hk1 hk0 hthin v hv lam a ha
  rw [hlam, map_one, one_mul] at hc
  have hTh : B.Th ell g = ∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g := by
    unfold Base.Th
    apply Finset.prod_congr rfl
    intro s hs
    rw [hpE s (Finset.mem_range.1 hs)]
  rw [hTh, hpE s₀ hs₀, hpE s₁ hs₁] at hc
  have hA' : (((2 * sig + rr : ℕ) : ℝ) + 2 * g * ell) ≤ a₀ := by exact_mod_cast hA
  have hB1' : 2 * (a₀ : ℝ) < b s₁ := by exact_mod_cast hB1
  have hbound : ∀ k : ℕ, C ((B.ℓ : O) ^ (2 * sig + rr)) *
        (∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2 *
        (u s₀ * (E s₀ : PowerSeries O)) ^ b s₀ ∈
      Ideal.span {C (ϖ ^ k), (u s₁ * (E s₁ : PowerSeries O)) ^ b s₁} → k ≤ e * (2 * a₀) := by
    intro k hk
    have h2 := (hVal O ϖ hϖ B.ℓ e hset.1 he hℓe E u hE1 hE2 hE3 hE4 hu ell g (2 * sig + rr) (b s₀)
      (b s₁) s₀ s₁ k h01 (by linarith) hB0 hk).2
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    have h3 : (k : ℝ) ≤ ((e * (2 * a₀) : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h3
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 hc
  by_cases ha0 : a = 0
  · exfalso
    have h1 := hbound (e * (2 * a₀) + 1) (Ideal.mem_span_pair.2 ⟨0, y, by
      rw [← hxy, ha0]
      simp⟩)
    omega
  · obtain ⟨k, w, hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    have h1 := hbound k (Ideal.mem_span_pair.2 ⟨x * C (w : O), y, by
      rw [← hxy, hw, map_mul]
      ring⟩)
    have h2 : ϖ ^ k ∣ (ϖ ^ e) ^ (2 * a₀) := by
      rw [← pow_mul]
      exact pow_dvd_pow _ h1
    rw [hw]
    exact Units.mul_left_dvd.2 (h2.trans (hℓe.pow_pow (n := 2 * a₀)).symm.dvd)
end Formalism.ExponentWindows.E
