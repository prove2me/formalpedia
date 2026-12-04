-- Prove2me | solution 1 for GlobalTheory.KZ.ES.Exact.rootF_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:20:23.282556+00:00
-- url     : https://prove2.me/submissions/6b1124f7-9beb-4a6a-a058-ac8f0e7df045

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerIntegrality
import Definitions.hex_f7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringGaloisStableOfKummerStatement
import Definitions.hex_93.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RootFFiniteGaloisIsPGroupStatement
import Definitions.hex_43.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationUniqueOnLthRootLevelFieldsStatement
import Definitions.hex_65.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoinStatement
import Definitions.hex_51.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPowOfGaussValuationCongrOneAlmostAllPrimes
import Theorems.hex_b5.hex_de.Thm_GlobalTheory_KZ_ES_Exact_mem_levF
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_2b.hex_3f.Thm_GlobalTheory_KZ_ES_RootGal_mem_levF
import Theorems.hex_8d.hex_a3.Thm_GlobalTheory_KZ_KmapA_un_map
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_QFam_HasQ_add
import Theorems.hex_95.hex_b5.Thm_GlobalTheory_QFam_QAllSubring_add
import Theorems.hex_6a.hex_82.Thm_GlobalTheory_QFam_QAllSubring_mul
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_3c.hex_85.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_add
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_b6.hex_41.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_add
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_d7.hex_fc.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_add
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.Exact
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.Exact
theorem _root_.solution (X : Tower Ω ε) (hst : ∀ (g : GQ) (W : ValuationSubring X.K), X.OverY W →
      X.OverY (W.comap (X.sl g).toRingEquiv.toRingHom)) (M₀ M m : ℕ) (U : X.Kˣ) (hU : U ∈ X.Un m)
    (x : AlgebraicClosure X.K) (hx : x ∈ rootF X M₀ M m U) :
    x ∈ IntermediateField.adjoin X.K {y : AlgebraicClosure X.K | ∃ U ∈ X.Un m,
      y ^ m = algebraMap X.K (AlgebraicClosure X.K) (U : X.K)} := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, _, rfl⟩ | ⟨γ, _, hγ⟩
    · exact IntermediateField.algebraMap_mem _ f
    · exact IntermediateField.subset_adjoin _ _ ⟨_, KmapA.un_map X _ (hst (ofSL γ)) m U hU, hγ⟩
  | algebraMap x =>
    obtain ⟨f, _, hf⟩ := (mem_levF X M₀ _).1 x.2
    have := IntermediateField.algebraMap_mem (IntermediateField.adjoin X.K {y : AlgebraicClosure X.K | ∃ U ∈ X.Un m,
      y ^ m = algebraMap X.K (AlgebraicClosure X.K) (U : X.K)}) f
    rw [hf] at this
    exact this
  | add x y _ _ hx hy => exact add_mem hx hy
  | inv x _ hx => exact inv_mem hx
  | mul x y _ _ hx hy => exact mul_mem hx hy
end GlobalTheory.KZ.ES.Exact
