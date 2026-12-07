-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSFT.Assemble.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:40:24.462292+00:00
-- url     : https://prove2.me/submissions/c0181880-146e-4165-8e97-71a46a32a9b7

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierCosetIndValBall
import Definitions.hex_25.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussian
import Theorems.hex_74.hex_a5.Thm_GroundTheory_Automorphic_GJMatrix_exists_eq_sum_prod_cosetInd
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall
import Theorems.hex_15.hex_f1.Thm_GroundTheory_LocalField_openCompletion_mem_iff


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
theorem _root_.solution {v : Pl} {Φ : (Fin 2 → Qv v) → ℂ} (hΦ : SB Φ) :
    ∃ (N : ℤ) (s : Finset (Fin 2 → Qv v)), Φ = ∑ a ∈ s, Φ a • cE N a := by
  have hopen : ∀ H ∈ Set.range (valBall (Qv v)), IsOpen (H : Set (Qv v)) := by
    rintro _ ⟨N, rfl⟩
    exact isOpen_valBall N
  have hbasis : ∀ W ∈ 𝓝 (0 : Qv v), ∃ H ∈ Set.range (valBall (Qv v)), (H : Set (Qv v)) ⊆ W := by
    intro W hW
    obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero_valBall.mem_iff.mp hW
    exact ⟨_, ⟨N, rfl⟩, hN⟩
  obtain ⟨_, ⟨N, rfl⟩, s, hs⟩ := GroundTheory.Automorphic.GJMatrix.exists_eq_sum_prod_cosetInd hopen hbasis hΦ.1 hΦ.2
  exact ⟨N, s, hs⟩
end GlobalTheory.CompanionTheory.RSFT.Assemble
