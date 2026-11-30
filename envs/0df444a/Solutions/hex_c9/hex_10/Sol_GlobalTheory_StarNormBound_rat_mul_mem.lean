-- Prove2me | solution 1 for GlobalTheory.StarNormBound.rat_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:12.976548+00:00
-- url     : https://prove2.me/submissions/7bb3a9a1-4016-40de-9ed6-530a7b791565

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Theorems.hex_2a.hex_f0.Thm_GlobalTheory_StarNormBound_norm_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)
namespace GlobalTheory.StarNormBound
theorem _root_.solution {q : ℚ} (hq : 0 ≤ q) {s : E} (hs : s ∈ normSums σ) : (q : E) * s ∈ normSums σ := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hq)
  have hden : (q.den : ℚ) ≠ 0 := by positivity
  have hq' : q = ((n * q.den : ℕ) : ℚ) * ((q.den : ℚ)⁻¹ * (q.den : ℚ)⁻¹) := by
    have h := Rat.num_div_den q
    rw [hn] at h
    conv_lhs => rw [← h]
    push_cast
    field_simp
  have hE : (q : E) = ((n * q.den : ℕ) : E) * (((q.den : ℚ)⁻¹ : ℚ) * ((q.den : ℚ)⁻¹ : ℚ) : E) := by
    conv_lhs => rw [hq']
    push_cast
    ring
  have key : (q : E) * s = (n * q.den) • (σ (((q.den : ℚ)⁻¹ : ℚ) : E) * (((q.den : ℚ)⁻¹ : ℚ) : E) * s) := by
    rw [nsmul_eq_mul, map_ratCast, hE]
    push_cast
    ring
  rw [key]
  exact AddSubmonoid.nsmul_mem _ (norm_mul_mem σ _ hs) _
end GlobalTheory.StarNormBound
