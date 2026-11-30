-- Prove2me | solution 1 for Formalism.ExponentWindows.E.arc_lift_of_localization_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:28:43.245059+00:00
-- url     : https://prove2.me/submissions/d5ae64a9-fabc-4740-b26d-b0ecfa989763

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_61.hex_ac.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_lc_pow
import Theorems.hex_8b.hex_de.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_polyAct_map
import Theorems.hex_e5.hex_b9.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_polyAct_shift
import Theorems.hex_06.hex_e8.Thm_P2M_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms___C_1a8cabde682e
import Theorems.hex_ee.hex_94.Thm_P2M_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms___XN_2d7994de708d
import Theorems.hex_ab.hex_c9.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_step2
import Theorems.hex_c6.hex_c8.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_step3
import Theorems.hex_6b.hex_9e.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_step4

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
open PowerSeries IteratedPhiHomomorphisms
namespace Formalism.ExponentWindows.E
theorem _root_.solution : ArcLiftOfLocalizationData := by
  intro O _ B n _ Cu abelian₂ g sig rr a₀ kap V₁ V₂ _ _ _ _ L₁ L₂ h c r₁ r₂ S₁ S₂ m ϖ H b kind U₁ U₂
    PP PP' _ hGX hGN hP4c₁ hP4c₂ hEq₁ hEq₂ hK2 hRD₁ hRD₂ hK32 hK34 hDc hPa₁ hPa₂ hP3₁ hP3₂
    hP4a₁ hP4a₂ hP4b₁ hP4b₂ hBr₁ hBr₂ hFl hP4d hCL hPP w hw
  obtain ⟨k, ε, hk, hε⟩ := hPP
  obtain ⟨x', hx'I, hx'c, hx'l⟩ := step2 g PP hGX hGN hP4c₂ hEq₂ hK2 hRD₂ hK32 hP4b₂ w hw.1 hw.2
  obtain ⟨z, hzim, hzl⟩ := step3 m g sig rr a₀ ϖ H b kind U₁ U₂ hRD₁ hRD₂ hPa₁ hPa₂ hP3₁ hP3₂
    hP4a₁ hP4a₂ hBr₁ hBr₂ hFl hP4d hCL x' hx'l
  obtain ⟨h4W, h4I⟩ := step4 g PP' hP4c₁ hEq₁ hK34 hDc hP4b₁ z hzl
  refine ⟨polyAct PP' (L₁.γ c) (z : V₁), k, ε, hk, ⟨h4I, h4W⟩, ?_⟩
  have hU := γ_XN L₂ c hGX hGN
  rw [polyAct_map h.f (L₁.γ c) (L₂.γ c) (h.γ_comm c) PP' z, hzim, lc_pow]
  have hsm : polyAct PP' (L₂.γ c) (C ((B.ℓ : O) ^ (2 * sig + 2 * a₀ + rr)) • (x' : V₂))
      = C ((B.ℓ : O) ^ (2 * sig + 2 * a₀ + rr)) • polyAct PP' (L₂.γ c) (x' : V₂) :=
    (polyAct_map (LinearMap.lsmul (PowerSeries O) V₂ (C ((B.ℓ : O) ^ (2 * sig + 2 * a₀ + rr))))
      (L₂.γ c) (L₂.γ c) (fun v => (γ_C L₂ c _ v).symm) PP' (x' : V₂)).symm
  rw [hsm]
  have h1 := polyAct_shift (L₂.γ c) _ hU PP' hx'I
  have e : C ((B.ℓ : O) ^ (2 * sig + 2 * a₀ + rr)) • polyAct PP' (L₂.γ c) (x' : V₂)
      - C ((ε : O) * (B.ℓ : O) ^ (2 * sig + 2 * a₀ + rr + k)) • w
      = C ((B.ℓ : O) ^ (2 * sig + 2 * a₀ + rr)) •
        ((polyAct PP' (L₂.γ c) (x' : V₂) - C (PP'.eval 1) • (x' : V₂))
          + C (PP'.eval 1) • ((x' : V₂) - C (PP.eval 1) • w)) := by
    have hc : C ((ε : O) * (B.ℓ : O) ^ (2 * sig + 2 * a₀ + rr + k))
        = C ((B.ℓ : O) ^ (2 * sig + 2 * a₀ + rr)) * (C (PP'.eval 1) * C (PP.eval 1)) := by
      rw [← map_mul, ← map_mul, mul_comm (PP'.eval 1), hε]
      congr 1
      ring
    rw [hc]
    simp only [smul_sub, smul_add, mul_smul]
    abel
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ hx'c))
end Formalism.ExponentWindows.E
