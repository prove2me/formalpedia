-- Prove2me | solution 1 for GlobalTheory.ThetaAllChar.thetaFacts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:28:24.985489+00:00
-- url     : https://prove2.me/submissions/27500e7d-6a21-4602-a44a-e6b276f2e170

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Theorems.hex_3a.hex_b7.Thm_GlobalTheory_ThetaAllChar_covolOneExists
import Theorems.hex_ac.hex_9a.Thm_GlobalTheory_ThetaAllChar_eq_mul_of_chi
import Theorems.hex_99.hex_df.Thm_GlobalTheory_ThetaAllChar_exists_theta_zero_ne
import Theorems.hex_ae.hex_93.Thm_GlobalTheory_ThetaAllChar_heisO_rat
import Theorems.hex_8e.hex_02.Thm_GlobalTheory_ThetaAllChar_heisenbergLemma
import Theorems.hex_be.hex_71.Thm_GlobalTheory_ThetaAllChar_isExpChar_of_isCharAF
import Theorems.hex_d6.hex_48.Thm_GlobalTheory_ThetaAllChar_isThetaCont_mul
import Theorems.hex_c9.hex_59.Thm_GlobalTheory_ThetaAllChar_isTheta_mul_star
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_ThetaAllChar_schur
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
namespace GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem thetaUnique (hψ : IsCharAF D.host.F ψ) (S T : HSp D) : ThetaUnique ψ S T := by
  intro ℓ hinv hℓ
  have hE := isExpChar_of_isCharAF hψ
  obtain ⟨g, hg, hg0⟩ := exists_theta_zero_ne hψ S T

  have hmul : ∀ h, IsThetaFunO ψ S T h → ∀ Φ, IsThetaFunO 1 S T Φ → ℓ (Φ * h) = ℓ h * Φ 0 := by
    intro h hh Φ hΦ
    have key := eq_mul_of_chi (m := ℓ ∘ₗ LinearMap.mulRight ℂ h) (κ := ℓ h) hψ (isThetaCont_mul hE hℓ hh) ?_ hΦ
    · simpa using key
    intro γ hγ
    obtain ⟨γ', rfl⟩ := hγ
    change ℓ (chi ψ S T _ * h) = ℓ h
    rw [← heisO_rat ⟨γ', rfl⟩ hh]
    exact hinv γ' h hh
  refine ⟨ℓ g / g 0, fun f hf => ?_⟩

  have e1 := hmul g hg (f * star g) (isTheta_mul_star hE.2.1 hf hg)
  have e2 := hmul f hf (g * star g) (isTheta_mul_star hE.2.1 hg hg)
  have e3 : f * star g * g = g * star g * f := by ring
  rw [e3, e2] at e1
  simp only [Pi.mul_apply, Pi.star_apply] at e1
  have hs : star (g 0) ≠ 0 := star_ne_zero.2 hg0
  have e4 : ℓ f * g 0 = ℓ g * f 0 := by
    apply mul_right_cancel₀ hs
    linear_combination e1
  rw [div_mul_eq_mul_div, eq_div_iff hg0]
  exact e4
end GlobalTheory.ThetaAllChar
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
theorem solution (D : D7) : ThetaFacts D := by
  intro ψ hψ S T
  refine ⟨schur hψ S T, thetaUnique hψ S T, ⟨covolOneExists S T, heisenbergLemma hψ S T⟩, ?_⟩
  obtain ⟨g, hg, h0⟩ := exists_theta_zero_ne hψ S T
  exact ⟨g, hg, fun h => h0 (by simp [h])⟩
