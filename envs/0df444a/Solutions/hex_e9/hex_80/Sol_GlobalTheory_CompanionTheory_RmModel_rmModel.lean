-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RmModel.rmModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:30.15424+00:00
-- url     : https://prove2.me/submissions/79e388d8-75c7-4bda-b60c-278e6850671a

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_e8.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableCoeffRowAct
import Definitions.hex_59.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtMulVec
import Definitions.hex_c7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineInverse
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylCharEqGtChar
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
import Definitions.hex_c1.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInfinitesimalCharacter
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationRepUnitaryModel
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_21.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightHermitianDerivation
import Theorems.hex_fc.hex_8c.Thm_GlobalTheory_CompanionTheory_RmModel_exists_frame
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_CompanionTheory_RmModel_frame_model
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_61.hex_f0.Thm_GlobalTheory_IsoTorus_exists_frame
import Theorems.hex_80.hex_c1.Thm_GlobalTheory_RealPar_exists_frame
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_32.hex_48.Thm_GlobalTheory_VolPairExists_exists_frame
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RmHol
open PositivityTheory.RgTw (Mat)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmModel
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RmModel
theorem _root_.solution : ∀ {n : ℕ} (ν : Fin n → ℤ), Antitone ν → ∃ (L : Type) (_ : NormedAddCommGroup L)
    (_ : InnerProductSpace ℂ L) (_ : FiniteDimensional ℂ L) (σ : Matrix.unitaryGroup (Fin n) ℂ →* (L →ₗ[ℂ] L))
    (K : Fin n → Fin n → Module.End ℂ L) (v : L), Formalism.REAL.GlRel K ∧
      (∀ a b (x y : L), ⟪K a b x, y⟫_ℂ = ⟪x, K b a y⟫_ℂ) ∧ IsDerivK σ K ∧ v ≠ 0 ∧
      Formalism.REAL.KHighest (fun _ => true) K (wtR ν) v ∧
      (∀ w : L, (∀ a b, a < b → K a b w = 0) → ∃ c : ℂ, w = c • v) ∧
      ∀ (k : Matrix.unitaryGroup (Fin n) ℂ) (z : Fin n → ℂ), k.1 = diagonal z → Function.Injective z →
        LinearMap.trace ℂ L (σ k) = weylChar ν z := by
  intro n ν hν
  obtain ⟨d, e, he⟩ := exists_frame ν
  exact ⟨EuclideanSpace ℂ (Fin d), inferInstance, inferInstance, inferInstance, frame_model e he hν⟩
end GlobalTheory.CompanionTheory.RmModel
