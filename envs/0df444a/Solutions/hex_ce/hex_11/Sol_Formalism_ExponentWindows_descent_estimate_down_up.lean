-- Prove2me | solution 1 for Formalism.ExponentWindows.descent_estimate_down_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T10:10:45.56019+00:00
-- url     : https://prove2.me/submissions/95599dac-6b64-4b2e-8c21-44dd7635f6e2

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_87.hex_e2.Thm_Formalism_ExponentWindows_exists_lift_of_dvd
import Theorems.hex_e9.hex_95.Thm_Formalism_ExponentWindows_down_scalar
import Theorems.hex_57.hex_83.Thm_Formalism_ExponentWindows_forward_of_lift
import Theorems.hex_e1.hex_e8.Thm_Formalism_ExponentWindows_II_of_decomp
import Theorems.hex_a5.hex_87.Thm_Formalism_ExponentWindows_dvd_of_down_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution : MDU := by
  intro O _ _ _ ϖ hϖ ℓ ell r p H b kind V hℓ hP hV hup s₀ s₁ h01 hs₁ hk₁ hk₀ hthin hb y
  have hs₀ : s₀ < ell := by omega
  constructor
  · intro hII
    refine forward_of_lift hs₁ (fun s hs hne => ?_) hII ?_
    · by_cases h0 : s = s₀
      · subst h0; rw [hk₀]; decide
      · rw [hthin s hs h0 hne]; decide
    intro d k h₁
    right
    refine exists_lift_of_dvd hϖ (hV s₁ hs₁) d k (fun φ hφ => ?_)
    obtain ⟨w, hw⟩ := down_scalar hϖ hP hup hs₁ hk₁ hII φ hφ d k h₁
    have hB : ∏ s ∈ Finset.range ell, p s ^ (if kind s = Kind.up then b s else 0) =
        p s₀ ^ b s₀ := by
      rw [Finset.prod_eq_single_of_mem s₀ (Finset.mem_range.2 hs₀) (fun s hs hne => ?_)]
      · rw [if_pos hk₀]
      · have : kind s ≠ Kind.up := by
          by_cases h : s = s₁
          · subst h; rw [hk₁]; decide
          · rw [hthin s (Finset.mem_range.1 hs) hne h]; decide
        rw [if_neg this, pow_zero]
    rw [hB] at hw
    exact dvd_of_down_up hϖ h01 hb (hP.1 s₀ hs₀) (hP.1 s₁ hs₁) (φ d) k w hw
  · rintro ⟨lam, ν, hν, rfl⟩
    exact II_of_decomp lam ν hν
end Formalism.ExponentWindows
