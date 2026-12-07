-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSFT.Assemble.fourier_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:43.024214+00:00
-- url     : https://prove2.me/submissions/ccbc619b-fe10-4543-8f22-d6fd56300d87

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierCosetIndValBall
import Definitions.hex_25.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussian
import Theorems.hex_95.hex_d4.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_gauss_step
import Theorems.hex_a7.hex_e1.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_finite_step
import Theorems.hex_25.hex_c1.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_sF_eq
import Theorems.hex_dc.hex_60.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_swap_step
import Theorems.hex_fe.hex_ee.Thm_GroundTheory_Automorphic_Adele2_adelicFourier2_schwartzBruhatTensor2
import Theorems.hex_2b.hex_79.Thm_GroundTheory_Automorphic_Adele2_mixedFourier2Schwartz_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R GlobalTheory.CompanionTheory.RSFT
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSFT GlobalTheory.CompanionTheory.RSFT.Assemble
namespace GlobalTheory.CompanionTheory.RSFT.Assemble
theorem _root_.solution (hB : B0) (γ : 𝓢(Fin 2 → mixedEmbedding.mixedSpace ℚ, ℂ)) (hγ : IsGauss γ) (S : Finset Pl)
    (Ψ : ∀ v : S, (Fin 2 → Qv v.1) → ℂ) (hΨ : ∀ v, SB (Ψ v)) (r : Fin 2 → 𝔸[ℚ]) :
    sFA (tst γ S Ψ) r = tst γ S (fun v => sF (localAdelicChar ℚ v.1) (Ψ v)) r := by
  have hp : Adele2.finPart ![r 1, -r 0] = ![Adele2.finPart r 1, -Adele2.finPart r 0] := by
    funext i
    fin_cases i <;> rfl
  have hs := swap_step S (fun v => localFourierPi (localAdelicChar ℚ v.1) (Ψ v))
    (fun v => sF (localAdelicChar ℚ v.1) (Ψ v)) (fun v r => sF_eq _ _) (Adele2.finPart r)
  have h1 : sFA (tst γ S Ψ) r = Adele2.mixedFourier2 ℚ γ (Adele2.infPart ![r 1, -r 0]) *
      Adele2.finiteFourier2 ℚ (restrictedTensor2 S Ψ) (Adele2.finPart ![r 1, -r 0]) := by
    rw [sFA, tst, Adele2.adelicFourier2_schwartzBruhatTensor2, Adele2.schwartzBruhatTensor2,
      Adele2.mixedFourier2Schwartz_apply]
  rw [h1, gauss_step γ hγ r, finite_step hB S Ψ hΨ, hp, hs]
  rfl
end GlobalTheory.CompanionTheory.RSFT.Assemble
