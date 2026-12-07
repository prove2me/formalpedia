-- Prove2me | solution 1 for Ad3.SchwartzSpaceL2.pfe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:23:56.50726+00:00
-- url     : https://prove2.me/submissions/35a1ea7c-2452-45ca-bf73-190b66b540be

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e1.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacterInverseIdentitySecond
import Theorems.hex_72.hex_88.Thm_Ad3_SchwartzSpaceL2_PFe_pure
import Theorems.hex_f0.hex_c5.Thm_Ad3_SchwartzSpaceL2_PFe_sum_pure_tensors_whittaker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
set_option linter.unusedSectionVars false
open Ad3.SchwartzSpaceL2.PFe
namespace Ad3.SchwartzSpaceL2
theorem _root_.solution : Ad3.SchwartzSpaceL2.SFe := by
  intro hDZ hWd hPure hLin hTr hTate F _ _ _ _ _ _ ψ hψ μ₁ μ₂ h₁ h₂ φ hφ c hc s hs0 hs1
  obtain ⟨n, f, g, hfg, rfl⟩ := hPure F φ hφ
  have hW := (sum_pure_tensors_whittaker hLin hψ h₁ h₂ hfg Finset.univ).2
  have hP := fun i => pure hDZ hWd hTr hTate hψ h₁ h₂ (hfg i).1 (hfg i).2 hc hs0 hs1
  have hL : (fun a : Fˣ => W2 ψ μ₁ μ₂ (∑ i, pt (f i) (g i)) (dg2 a 1 * w0) *
      (((μ₁ a * μ₂ a * c a)⁻¹ : ℂˣ) : ℂ) * mp a (1 / 2 - s)) =
      fun a => ∑ i, W2 ψ μ₁ μ₂ (pt (f i) (g i)) (dg2 a 1 * w0) *
        (((μ₁ a * μ₂ a * c a)⁻¹ : ℂˣ) : ℂ) * mp a (1 / 2 - s) := by
    funext a
    rw [hW, Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
  have hR : (fun a : Fˣ => W2 ψ μ₁ μ₂ (∑ i, pt (f i) (g i)) (dg2 a 1) * ((c a : ℂˣ) : ℂ) *
      mp a (s - 1 / 2)) =
      fun a => ∑ i, W2 ψ μ₁ μ₂ (pt (f i) (g i)) (dg2 a 1) * ((c a : ℂˣ) : ℂ) * mp a (s - 1 / 2) := by
    funext a
    rw [hW, Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
  rw [hL, hR]
  refine ⟨integrable_finset_sum _ fun i _ => (hP i).1, integrable_finset_sum _ fun i _ => (hP i).2.1, ?_⟩
  rw [integral_finset_sum _ fun i _ => (hP i).1, integral_finset_sum _ fun i _ => (hP i).2.1,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hP i).2.2
end Ad3.SchwartzSpaceL2
