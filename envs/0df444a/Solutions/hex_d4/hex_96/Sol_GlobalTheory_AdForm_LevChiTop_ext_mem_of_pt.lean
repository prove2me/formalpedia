-- Prove2me | solution 1 for GlobalTheory.AdForm.LevChiTop.ext_mem_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:41:47.675934+00:00
-- url     : https://prove2.me/submissions/33642a4e-6e5d-4676-ad46-e9b8372fc43f

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_98.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StpTopIdxEq
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Definitions.hex_32.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElt
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_32.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChiPowOfLevG
import Theorems.hex_95.hex_76.Thm_GlobalTheory_AdForm_LevChiTop_Deep_ext
import Theorems.hex_64.hex_80.Thm_GlobalTheory_AdForm_LevChiTop_exists_ka
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_26.hex_89.Thm_Formalism_L2_Col_DecoF_mv_smul
import Theorems.hex_81.hex_1e.Thm_Formalism_L2_Col_DecoSet_til_smul
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_34.hex_db.Thm_Formalism_L2_Col_PtY_mv_smul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_79.hex_9a.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_per
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_af.hex_9c.Thm_GlobalTheory_Mem_Col2_TilX_exists_ka
import Theorems.hex_86.hex_88.Thm_GlobalTheory_Mem_Col2_TwP_eq_extM_of_laws
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.LevChiTop
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open GlobalTheory.Mem.Col2.TilX
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 3200000
namespace GlobalTheory.AdForm.LevChiTop
theorem _root_.solution (l : I.Laws) (u : B.Word) (a : I.ι) {Ch : Type} {chOf : (I.stp u a B.R.m).Cl → Ch}
    {Lb : Ch → Submodule (𝓞 B.host.E) (Fin (B.R.N B.R.m) → B.host.E)}
    {U : Ch → Subgroup (GA B (B.R.N B.R.m))} {chi : ∀ β, U β →* ℂˣ} {y : (I.stp u a B.R.m).Cl → GA B (B.R.N B.R.m)}
    {st : ∀ c, (I.stp u a B.R.m).Stab c → GL (Fin (B.R.N B.R.m)) B.host.E} {k : Ch → GA B (B.R.N B.R.m)}
    (hR : I.Reads u a B.R.m chOf Lb U chi y st k)
    (hT : ∀ β (d : XPt (B.primes X) B.R I.sel (I.tup a)) (g' : GA B (B.R.N B.R.m - 1)), PtOf g' d →
      PtOf (extGL (N_m_succ B.R) g' * k β) (tilF (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u d))
    {Lb' U' chi' y' lat' st'} (hK : I.ReadsP a Lb' U' chi' y' lat' st') (c : (I.stX a).Cl) (x : U')
    (q : XPt (B.primes X) B.R I.sel (I.tup a)) (hq : PtOf (y' c * x.1) q) :
    ∃ h : extGL (N_m_succ B.R) x.1 ∈ U (chOf ((I.perIn u a).tilC c)), chi _ ⟨_, h⟩ = chi' x := by
  obtain ⟨κ', hg, hact⟩ := (hK.lev c x.1 q hq).1 x.2
  have hchr := hK.chr c x κ' hg (hact ▸ hq)
  have hm := (I.stp u a B.R.m).mv_smul (I.perIn u a).b0 ((I.perIn u a).tilPt c)
  obtain ⟨m, hmm⟩ : ∃ m, m = (I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c) := ⟨_, rfl⟩
  rw [← hmm] at hm
  have hm1 : ((I.stp u a B.R.m).act (I.perIn u a).b0 m ((I.stp u a B.R.m).rep ((I.perIn u a).tilC c))).1.1 =
      tilF (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u ((I.stX a).rep c).1.1 :=
    congrArg (fun d : (I.stp u a B.R.m).D (I.perIn u a).b0 => d.1.1) hm
  have hts := (l.per u a).til_smul c.1 κ' ((I.stX a).rep c)
  have hm2' : (I.stp u a B.R.m).act (I.perIn u a).b0 ((I.perIn u a).ext c.1 κ' * m) ((I.stp u a B.R.m).rep ((I.perIn u a).tilC c)) =
      (I.perIn u a).til c.1 ((I.stX a).act c.1 κ' ((I.stX a).rep c)) := by
    refine Eq.trans ?_ hts.symm
    refine (@mul_smul _ _ _ ((I.stp u a B.R.m).actD (I.perIn u a).b0).toSemigroupAction _ _ _).trans ?_
    exact congrArg ((I.stp u a B.R.m).act (I.perIn u a).b0 ((I.perIn u a).ext c.1 κ')) hm
  have hm2 : ((I.stp u a B.R.m).act (I.perIn u a).b0 ((I.perIn u a).ext c.1 κ' * m) ((I.stp u a B.R.m).rep ((I.perIn u a).tilC c))).1.1 =
      tilF (Pr := B.primes X) (R := B.R) I.sel (I.tup a) u q := by
    rw [hm2', ← hact]
    rfl
  obtain ⟨κ₁, e₁, c₁⟩ := exists_ka I u a hR ((I.perIn u a).tilC c) (extGL (N_m_succ B.R) (y' c)) m
    (by have h := hT (chOf ((I.perIn u a).tilC c)) _ _ (hK.pt c); rw [← hm1] at h; exact h)
  obtain ⟨κ₂, e₂, c₂⟩ := exists_ka I u a hR ((I.perIn u a).tilC c) (extGL (N_m_succ B.R) (y' c * x.1)) ((I.perIn u a).ext c.1 κ' * m)
    (by have h := hT (chOf ((I.perIn u a).tilC c)) _ _ hq; rw [← hm2] at h; exact h)
  have hg1 : (I.stp u a B.R.m).gam (I.perIn u a).b0 ((I.perIn u a).ext c.1 κ') = 1 := by
    have h1 := TwP.eq_extM_of_laws (N_m_succ B.R) _ _ (fun z => (l.per u a).gam_ini c.1 κ' z) (fun z => (l.per u a).gam_last c.1 κ' z)
    have h2 : ((I.perIn u a).S'.gam c.1 κ').1 = 1 := congrArg Units.val hg
    rw [h2, extM_one] at h1
    exact Units.ext h1
  have hg2 : (I.stp u a B.R.m).gam (I.perIn u a).b0 ((I.perIn u a).ext c.1 κ' * m) = (I.stp u a B.R.m).gam (I.perIn u a).b0 m := by
    rw [map_mul, hg1, one_mul]
  have e₃ : extGL (N_m_succ B.R) (y' c) * κ₁.1 = extGL (N_m_succ B.R) (y' c * x.1) * κ₂.1 :=
    e₁.symm.trans ((congrArg (fun t => bc (inclE (F := B.host.F) (FiniteAdeleRing (𝓞 B.host.F) B.host.F)) t *
      y ((I.perIn u a).tilC c)) hg2).symm.trans e₂)
  have e₄ : extGL (N_m_succ B.R) x.1 = (κ₁ * κ₂⁻¹).1 := by
    rw [map_mul, mul_assoc] at e₃
    show _ = κ₁.1 * κ₂.1⁻¹
    rw [mul_left_cancel e₃, mul_inv_cancel_right]
  have c₃ : (I.stp u a B.R.m).chr (I.perIn u a).b0 ((I.perIn u a).ext c.1 κ' * m) =
      (I.stX a).chr c.1 κ' * (I.stp u a B.R.m).chr (I.perIn u a).b0 m := by
    rw [map_mul]
    exact congrArg (· * (I.stp u a B.R.m).chr (I.perIn u a).b0 m) ((l.per u a).chr_ext c.1 κ')
  have c₄ : (chi _ κ₂)⁻¹ = chi' x * (chi _ κ₁)⁻¹ := by
    refine Units.ext ?_
    rw [Units.val_mul, c₁, c₂, hchr, ← map_mul, ← Units.val_mul]
    exact congrArg (fun t : B.LLˣ => B.embLL (t : B.LL)) c₃
  refine ⟨e₄ ▸ (κ₁ * κ₂⁻¹).2, ?_⟩
  have e₅ : (⟨extGL (N_m_succ B.R) x.1, e₄ ▸ (κ₁ * κ₂⁻¹).2⟩ : U (chOf ((I.perIn u a).tilC c))) = κ₁ * κ₂⁻¹ := Subtype.ext e₄
  rw [e₅, map_mul, map_inv, c₄, mul_comm (chi' x), mul_inv_cancel_left]
end GlobalTheory.AdForm.LevChiTop
