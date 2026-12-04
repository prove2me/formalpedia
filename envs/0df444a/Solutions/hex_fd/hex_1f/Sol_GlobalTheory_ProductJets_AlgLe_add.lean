-- Prove2me | solution 1 for GlobalTheory.ProductJets.AlgLe.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:27:32.896714+00:00
-- url     : https://prove2.me/submissions/0861c4be-bc6d-4bb7-aa3c-d224fe1c95ad

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_44.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateThetaJetsDenominatorBoundStatement
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_78.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProduct
import Theorems.hex_04.hex_dc.Thm_GlobalTheory_ProductJets_lamC_coe
import Theorems.hex_cb.hex_3e.Thm_Formalism_L2_KerInert_Sigma_lamC_coe
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_d9.hex_14.Thm_Formalism_MainNotions_GL3r7_OddThetaSeventhForm_to
import Theorems.hex_88.hex_57.Thm_Formalism_MainNotions_GL3r7_StatementThetaABFamily_to
import Theorems.hex_3c.hex_c4.Thm_Formalism_MainNotions_GL3r7_StatementThetaAB_to
import Theorems.hex_b2.hex_05.Thm_Formalism_MainNotions_GL3r7_gal1v7_to
import Theorems.hex_0f.hex_c1.Thm_Formalism_MainNotions_GL3r7_odd4v7_to
import Theorems.hex_9b.hex_a1.Thm_Formalism_MainNotions_GL3r7_odd7_to
import Theorems.hex_34.hex_14.Thm_Formalism_MainNotions_GL3r7_transInv7_to
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5a.hex_9b.Thm_GlobalTheory_EvenTheta_lamC_coe
import Theorems.hex_e2.hex_0f.Thm_GlobalTheory_ModelDouble_lamC_coe
import Theorems.hex_f9.hex_8d.Thm_GlobalTheory_SerTransport_lamC_coe
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_5c.hex_de.Thm_GlobalTheory_ThetaPar_ModelPoint_lamC_coe
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ProductJets
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
namespace GlobalTheory.ProductJets
namespace AlgLe
theorem _root_.solution {x y : ℂ} {t : ℝ} (h : AlgLe lam x t) (h' : AlgLe lam y t) :
    AlgLe lam (x + y) t := by
  obtain ⟨hx, h⟩ := h
  obtain ⟨hy, h'⟩ := h'
  lift x to Qbar using hx
  lift y to Qbar using hy
  refine ⟨add_mem x.2 y.2, ?_⟩
  rw [← AddMemClass.coe_add, lamC_coe, map_add]
  rw [lamC_coe] at h h'
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
end AlgLe
end GlobalTheory.ProductJets
