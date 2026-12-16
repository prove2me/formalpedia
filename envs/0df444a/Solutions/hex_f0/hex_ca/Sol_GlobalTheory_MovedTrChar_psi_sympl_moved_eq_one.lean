-- Prove2me | solution 1 for GlobalTheory.MovedTrChar.psi_sympl_moved_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:58:10.121173+00:00
-- url     : https://prove2.me/submissions/5f34a35d-d1dd-4e93-bcc5-105afce2624d

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Definitions.hex_f4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulSymplecticPairingCharacterTrivialStatement
import Definitions.hex_61.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatMulInvIdealLatticeMemIntegralStatement
import Definitions.hex_e9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharHalfSymplecticMovedFinitePointTrivia
import Theorems.hex_a8.hex_4f.Thm_GlobalTheory_MovedTrChar_recon_ex
import Theorems.hex_5d.hex_e5.Thm_GlobalTheory_MovedTrChar_recon_uniq
import Theorems.hex_2b.hex_36.Thm_GlobalTheory_MovedTrChar_finPt_parts
import Theorems.hex_dc.hex_4e.Thm_GlobalTheory_MovedTrChar_uComp
import Theorems.hex_6d.hex_48.Thm_GlobalTheory_MovedTrChar_symplOH_neg_self
import Theorems.hex_31.hex_a1.Thm_GlobalTheory_MovedTrChar_ent_smul
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_c3.hex_d9.Thm_Formalism_IndefR_Fin_symplOH_add_left
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_28.hex_ab.Thm_GlobalTheory_FinTranslate_symplOH_add_left
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_FinTranslate_symplOH_self
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_3f.hex_f3.Thm_GlobalTheory_OrientedHeis_symplOH_self
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_83.hex_72.Thm_GlobalTheory_T_exists_nsmul_symplecticPairing_character_trivial
import Theorems.hex_dd.hex_d4.Thm_GlobalTheory_T_exists_pos_nat_mul_inv_idealLattice_mem_integral
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MovedTrChar
open GlobalTheory.BotClassDict (finQ finStd)
set_option maxHeartbeats 1000000
namespace GlobalTheory.MovedTrChar
theorem _root_.solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) {a d : ℕ} (hS : S.rank = a) (hT : T.rank = d)
  (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (r : D.host.E), Setup ψ θ S T cc δ r →
  ∀ (x : Formalism.MainNotions.StandardLatticesGL3.GA D a) (y : Formalism.MainNotions.StandardLatticesGL3.GA D d) (g : GA D S) (h : GA D T), IsFinPt S g x → IsFinPt T h y →
  ∀ z : Matrix (Fin d) (Fin a) D.host.E,
  ∃ n : ℕ, 0 < n ∧ ∀ z', Formalism.MainNotions.StandardLatticesGL3.CloseTo D cc n (x : GL (Fin a) (Formalism.MainNotions.StandardLatticesGL3.AE D)) (y : GL (Fin d) (Formalism.MainNotions.StandardLatticesGL3.AE D)) z z' →
    ψ (symplOH S T (finPt hS hT r z') (actO S T g h (finPt hS hT r z) - finPt hS hT r z')) = 1 := by
  intro D ψ θ S T a d hS hT cc δ r hset x y g h hg hh z
  subst hS; subst hT
  obtain ⟨A0, hA0⟩ : ∃ A0, A0 = actO S T g h (finPt rfl rfl r z) := ⟨_, rfl⟩
  obtain ⟨N, hN, hC⟩ := GlobalTheory.T.exists_nsmul_symplecticPairing_character_trivial ψ hset.std.1.1 hset.std.1.2.1 S T A0
  obtain ⟨M, hM, hMint⟩ := GlobalTheory.T.exists_pos_nat_mul_inv_idealLattice_mem_integral cc r
  refine ⟨N * M, by positivity, fun z' hz' => ?_⟩
  choose t ht hte using hz'
  obtain ⟨u, hu⟩ : ∃ u : WO S T, u = A0 - finPt rfl rfl r z' := ⟨_, rfl⟩
  choose v hv1 hv2 using fun i j => recon_ex (D := D) ((M : Formalism.MainNotions.StandardLatticesGL3.AE D) * (Formalism.MainNotions.StandardLatticesGL3.inc D r⁻¹ * t i j))
  have hNv : ∀ i j, (N • Matrix.of v : WO S T) i j = (N : AE D) * v i j := fun i j => by
    rw [Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul]
  have hmap : (finPt (S := S) (T := T) rfl rfl r z).map (finQ D) = (-(Formalism.MainNotions.StandardLatticesGL3.inc D r⁻¹)) • z.map (Formalism.MainNotions.StandardLatticesGL3.inc D) := by
    ext i j; rw [Matrix.map_apply, (finPt_parts S T r z i j).2, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, neg_mul]
  have huv : u = N • (Matrix.of v) := by
    ext i j
    have e1 := (uComp S T hset.gS hset.gT x y g h hg hh _ (fun i j => (finPt_parts S T r z i j).1) i j)
    have e2 := finPt_parts S T r z' i j
    apply recon_uniq
    · rw [hNv, map_mul, hv1, mul_zero, hu, Matrix.sub_apply, map_sub, hA0, e1.1, e2.1, sub_zero]
    · rw [hNv, map_mul, hv2]
      rw [hu, Matrix.sub_apply, map_sub]
      rw [hA0, e1.2, e2.2]
      rw [hmap]
      rw [ent_smul]
      rw [map_natCast]
      have h3 := hte i j
      rw [Matrix.sub_apply, Matrix.map_apply] at h3
      push_cast at h3 ⊢
      linear_combination (Formalism.MainNotions.StandardLatticesGL3.inc D r⁻¹) * h3
  have hself : symplOH S T (-u) u = 0 := symplOH_neg_self S T u
  have hsum : finPt rfl rfl r z' + u = A0 := by rw [hu]; abel
  have geq : actO S T g h (finPt rfl rfl r z) - finPt rfl rfl r z' = u := by subst hA0; exact hu.symm
  have h1 := Formalism.IndefR.Fin.symplOH_add_left S T (finPt rfl rfl r z') u u
  rw [hsum, GlobalTheory.FinTranslate.symplOH_self, add_zero] at h1
  rw [geq, ← h1, huv]
  exact hC _ (fun i j => hv1 i j) (fun i j => by rw [Matrix.of_apply, hv2]; exact hMint _ (ht i j))
end GlobalTheory.MovedTrChar
