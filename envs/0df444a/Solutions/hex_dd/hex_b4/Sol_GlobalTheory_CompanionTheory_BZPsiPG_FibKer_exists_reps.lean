-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPsiPG.FibKer.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:03:32.776649+00:00
-- url     : https://prove2.me/submissions/5fbb04ac-4aff-4997-8b33-ad6cf239323f

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_52.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentTopMemParabolicStatement
import Definitions.hex_0c.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolicStatement
import Definitions.hex_60.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviDecompStatement
import Definitions.hex_0d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecompStatement
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinearChangeStatement
import Definitions.hex_88.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompParabolicMaximalCompactStatement
import Definitions.hex_67.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumOverCompactCosetsJacquetKernelStatement
import Definitions.hex_93.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedSectionSupportedOpenStatement
import Definitions.hex_c0.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionLocallyConstantCompactStatement
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet
import Definitions.hex_15.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfEigOfMemTwKer
import Definitions.hex_3c.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTopRepresentationStatement
import Definitions.hex_56.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothFibreActionStatement
import Definitions.hex_77.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticePeriodicityStatement
import Definitions.hex_d6.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCosetIndicatorSumStatement
import Definitions.hex_a1.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCosetIndicatorSumStatement
import Definitions.hex_0b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureCosetNeZeroStatement
import Definitions.hex_e8.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetFunctionTranslateJacquetKernelStatement
import Definitions.hex_14.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetFunctionJacquetKernelStatement
import Definitions.hex_21.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureKernelMemJacquetKernelStatement
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteJacquetKernelCommonLatticeStatement
import Definitions.hex_a0.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelLatticeConjCompactStatement
import Definitions.hex_48.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionUnipotentActionStatement
import Definitions.hex_8d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFibreFunctionsCompactStatement
import Definitions.hex_3a.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedVanishingOnCompactStatement
import Definitions.hex_06.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerOfFibIntEqZero
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
namespace GlobalTheory.CompanionTheory.BZPsiPG.FibKer
theorem _root_.solution {L : Type} [Group L] (K : Subgroup L) (hK : K.FiniteIndex) :
    ∃ T : Finset L, T.Nonempty ∧ ∀ x : L, ∃! t, t ∈ T ∧ t⁻¹ * x ∈ K := by
  classical
  haveI : Fintype (L ⧸ K) := Fintype.ofFinite _
  refine ⟨(Finset.univ : Finset (L ⧸ K)).image Quotient.out, ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk 1))⟩, ?_⟩
  intro x
  refine ⟨(QuotientGroup.mk x : L ⧸ K).out, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
  · exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  · rintro t ⟨ht, hx⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
    have : q = (QuotientGroup.mk x : L ⧸ K) := by
      rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq.2 hx
    rw [this]
end GlobalTheory.CompanionTheory.BZPsiPG.FibKer
