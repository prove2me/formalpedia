-- Prove2me | solution 1 for GlobalTheory.ThK.DescB.LevRatInv.plane_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:02:24.911356+00:00
-- url     : https://prove2.me/submissions/5b32d897-7dec-405f-81ee-116bf899f588

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_11.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTwoLaws
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_9a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneThetaIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkewStatement
import Definitions.hex_c7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingRationalLeviStatement
import Definitions.hex_da.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedPlaneTowerDecomp
import Theorems.hex_5b.hex_bb.Thm_GlobalTheory_ThK_DescB_LevRatInv_det_ne_zero_of_cartan
import Theorems.hex_f6.hex_63.Thm_GlobalTheory_HeckeObjectExamples_sigma_invol
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_LeviLine_sigma_invol
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_14.hex_ac.Thm_GlobalTheory_T_isotropic_plane_restricted_skew
import Theorems.hex_c3.hex_48.Thm_GlobalTheory_T_unipotent_quotient_unit_volume
import Theorems.hex_15.hex_69.Thm_GlobalTheory_ThK_DescB_NextStep_exists_levi_of
import Theorems.hex_1e.hex_81.Thm_PI_VolStabS_sigma_invol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.LevRatInv
open GlobalTheory.LeviLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.DescB.LevRatInv
theorem _root_.solution (B : Base F E) (hB : B.IsGood σ) {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}
    (hsk : ∀ i j, σ (Y.J j i) = -Y.J i j) (hI : IsIsoPlane σ B H Y Y₁) :
    (∃ (t : (AE F E)ˣ) (m : UA σ Y.J), IsLevi (W₁ := Y₁) H t 1 m ∧ 1 < (absE F E t : ℝ)) ∧
    (∃ (μ : Measure (unip σ Y H)) (𝓕 : Set (unip σ Y H)), μ.IsHaarMeasure ∧
        IsFundamentalDomain ((ratU σ Y.J).subgroupOf (unip σ Y H)) 𝓕 μ ∧ μ 𝓕 = 1) ∧
    (∀ γ ∈ ratU σ Y₁.J, ∃ m ∈ ratU σ Y.J, IsLevi (W₁ := Y₁) H 1 γ m) := by
  have hcm := hB.cm
  refine ⟨GlobalTheory.ThK.DescB.NextStep.exists_levi_of hcm hsk hI.2.1 hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2.1,
    GlobalTheory.T.unipotent_quotient_unit_volume F E σ B hB n n₁ Y Y₁ H hsk hI, ?_⟩
  have w : InfinitePlace F := Classical.arbitrary _
  exact GlobalTheory.T.isotropic_plane_restricted_skew F E σ (sigma_invol hcm) n n₁ Y Y₁ H hsk hI.2.1 hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2.1 hI.2.2.2.2.2.1
    (det_ne_zero_of_cartan _ (hI.2.2.2.2.2.2.2 w))
end GlobalTheory.ThK.DescB.LevRatInv
