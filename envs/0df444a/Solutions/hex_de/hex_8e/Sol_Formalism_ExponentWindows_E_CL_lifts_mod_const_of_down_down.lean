-- Prove2me | solution 1 for Formalism.ExponentWindows.E.CL.lifts_mod_const_of_down_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:00:45.641656+00:00
-- url     : https://prove2.me/submissions/ef785fd6-6cc6-49ff-b4d5-5dec9c57c79f

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_84.hex_ee.Thm_Formalism_ExponentWindows_E_CL_NN_zero
import Theorems.hex_63.hex_a4.Thm_Formalism_ExponentWindows_E_CL_lift_L
import Theorems.hex_ae.hex_4f.Thm_Formalism_ExponentWindows_E_CL_extL_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.CL
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.CL
theorem _root_.solution : ConstLiftDD := by
  intro hM O _ _ _ ϖ hϖ ℓ ell r₁ r₂ a₀ rr p H b kind U₁ U₂ prL hS hL hr s₀ s₁ h01 hs₁ hk₁ hk₀ hth
    ρ fρ hρ hmin hf₁ hf₀ y hy
  obtain ⟨h2, hP, hsat₁, hsat₂, hup⟩ := hS
  obtain ⟨lam, lam', ν, hν, rfl⟩ :=
    (hM O ϖ hϖ ℓ ell r₂ p H b kind U₂ h2 hP hsat₂ hup s₀ s₁ h01 hs₁ hk₁ hk₀ hth ρ fρ hρ hmin hf₁
      hf₀ y).1 hy
  obtain ⟨lam₁, h₁⟩ := lift_L hL hr lam
  obtain ⟨lam₁', h₁'⟩ := lift_L hL hr lam'
  refine ⟨abelian₂ p H ell • cst lam₁ + (abelian₂ p H ell * fρ) • cst lam₁', ν,
    (hM O ϖ hϖ ℓ ell r₁ p H b kind U₁ h2 hP hsat₁ hup s₀ s₁ h01 hs₁ hk₁ hk₀ hth ρ fρ hρ hmin hf₁
      hf₀ _).2 ⟨lam₁, lam₁', 0, NN_zero _ _ _ _ _ _ _, by simp⟩, hν, ?_⟩
  rw [map_add, extL_term prL _ _ h₁, extL_term prL _ _ h₁', smul_add, smul_add]
end Formalism.ExponentWindows.E.CL
