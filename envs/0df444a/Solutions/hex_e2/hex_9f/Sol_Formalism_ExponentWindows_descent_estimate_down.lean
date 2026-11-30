-- Prove2me | solution 1 for Formalism.ExponentWindows.descent_estimate_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:14:41.292632+00:00
-- url     : https://prove2.me/submissions/abf79d40-0a20-40a1-8c5f-aca2753d91fe

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
import Theorems.hex_87.hex_e2.Thm_Formalism_ExponentWindows_exists_lift_of_dvd
import Theorems.hex_e9.hex_95.Thm_Formalism_ExponentWindows_down_scalar
import Theorems.hex_57.hex_83.Thm_Formalism_ExponentWindows_forward_of_lift
import Theorems.hex_e1.hex_e8.Thm_Formalism_ExponentWindows_II_of_decomp
import Theorems.hex_29.hex_e2.Thm_Formalism_ExponentWindows_pow_dvd_of_const_mem_span
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution : MD := by
  intro O _ _ _ ϖ hϖ ℓ ell r p H b kind V hℓ hP hV hup s₁ hs₁ hk₁ hthin y
  constructor
  · intro hII
    refine forward_of_lift hs₁ (fun s hs hne => by rw [hthin s hs hne]; decide) hII ?_
    intro d k h₁
    by_cases hb : b s₁ = 0
    · exact Or.inl hb
    right
    refine exists_lift_of_dvd hϖ (hV s₁ hs₁) d k (fun φ hφ => ?_)
    obtain ⟨w, hw⟩ := down_scalar hϖ hP hup hs₁ hk₁ hII φ hφ d k h₁
    have hB : ∏ s ∈ Finset.range ell, p s ^ (if kind s = Kind.up then b s else 0) = 1 := by
      refine Finset.prod_eq_one (fun s hs => ?_)
      have : kind s ≠ Kind.up := by
        by_cases h : s = s₁
        · subst h; rw [hk₁]; decide
        · rw [hthin s (Finset.mem_range.1 hs) h]; decide
      rw [if_neg this, pow_zero]
    rw [hB, one_mul] at hw
    have hw1 : PowerSeries.C (ϖ ^ k) * w - PowerSeries.C (φ d) ∈ Ideal.span {p s₁} :=
      Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ hb) hw
    apply pow_dvd_of_const_mem_span O ϖ hϖ (ℓ ^ s₁) (p s₁) (hP.1 s₁ hs₁) (Nat.one_le_pow _ _ (by omega))
      (φ d) k 0 w
    have e : PowerSeries.C (ϖ ^ 0) * (PowerSeries.C (φ d) - PowerSeries.C (ϖ ^ k) * w) =
        -(PowerSeries.C (ϖ ^ k) * w - PowerSeries.C (φ d)) := by simp
    rw [e]
    exact Submodule.neg_mem _ hw1
  · rintro ⟨lam, ν, hν, rfl⟩
    exact II_of_decomp lam ν hν
end Formalism.ExponentWindows
