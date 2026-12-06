-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_RealCountG_dual_stable__84f2ffa9748c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:32:59.975661+00:00
-- url     : https://prove2.me/submissions/b4b12ed1-6777-4035-8651-1dd8448e2177

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_7b.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVectorStatement
import Definitions.hex_16.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParthasarathyRaoVaradarajanStatement
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightAntitoneOfFiniteDimensionalStable
import Definitions.hex_95.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeStable
import Definitions.hex_fa.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDualLieFamilyStatement
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantIntertwinesDualStatement
import Definitions.hex_c0.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteWeightsInvariantHomStatement
import Definitions.hex_dc.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantExtendingStatement
import Definitions.hex_a8.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightsDominatedStatement
import Definitions.hex_bf.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBoundStatement
import Definitions.hex_32.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceFactorTensorDecompStatement
import Definitions.hex_38.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualOperatorCommutesLieStatement
import Definitions.hex_fa.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightTraceFormulaStatement
import Definitions.hex_f6.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicWeightsCoefficientStatement
import Definitions.hex_ee.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedTraceWeylCharacterStatement
import Definitions.hex_43.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalMemUnitary
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3f.hex_bf.Thm_GlobalTheory_T_dual_operator_commutes_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG
namespace GlobalTheory.CompanionTheory.RealCountG
theorem _root_.solution {n : ℕ} (E : KMod n) (T : E.V →L[ℂ] E.V) (hT : ∀ k, T * E.ρ k = E.ρ k * T)
    (G : Fin n → Fin n → Module.End ℂ (E.V →L[ℂ] ℂ)) (hG : IsDualFam E G) (μ : Fin n → ℝ) :
    ∀ ξ ∈ hwOf G μ, (dualT E T : (E.V →L[ℂ] ℂ) →ₗ[ℂ] (E.V →L[ℂ] ℂ)) ξ ∈ hwOf G μ := by
  intro ξ hξ
  have hc := GlobalTheory.T.dual_operator_commutes_lie E T hT G hG
  refine ⟨fun a => ?_, fun a b hab he => ?_⟩
  · show G a a (dualT E T ξ) = _
    rw [← hc, hξ.1 a, map_smul]
    rfl
  · show G a b (dualT E T ξ) = 0
    rw [← hc, hξ.2 a b hab he, map_zero]
end GlobalTheory.CompanionTheory.RealCountG
