-- Prove2me | solution 2 for GlobalTheory.OneMapRef.FrameConst.exists_frConst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:39:37.439686+00:00
-- url     : https://prove2.me/submissions/3b3f11ca-3e09-4b95-a107-3bf99f802d57

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
import Definitions.hex_e3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilVacuumFiniteSelfDualLatticeSplittingStatement
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinUnitIsDetRoot
import Definitions.hex_28.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstOrtho
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymplecticBasesMatched
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaCharacterUnramified
import Definitions.hex_d4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSqGaussProd
import Definitions.hex_a1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPointMovesAdelicThetaByDetCharacterStatement
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_72.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormGaloisEquivariance
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormScalarExtension
import Theorems.hex_5d.hex_27.Thm_GlobalTheory_OneMapRef_FrameConst_le_of_isAA
import Theorems.hex_45.hex_8e.Thm_GlobalTheory_OneMapRef_FrameConst_eq_one_of_rat
import Theorems.hex_fa.hex_5f.Thm_GlobalTheory_OneMapRef_FrameConst_frOf_injective
import Theorems.hex_e5.hex_75.Thm_GlobalTheory_OneMapRef_FrameConst_thR_smul
import Theorems.hex_bf.hex_92.Thm_GlobalTheory_OneMapRef_FrameConst_hostHalfRoot_add_conj_eq_one
import Theorems.hex_52.hex_4d.Thm_GlobalTheory_OneMapRef_FrameConst_isRelTraceOneIdempotentModTwo_hostElement
import Theorems.hex_f3.hex_35.Thm_GlobalTheory_OneMapRef_FrameConst_om_vac_move
import Theorems.hex_4c.hex_b4.Thm_GlobalTheory_OneMapRef_FrameConst_exists_const
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_05.hex_51.Thm_Formalism_L2_Theta_ThetaTied_exists_const
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_0a.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqGlue_theta
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_49.hex_c3.Thm_GlobalTheory_AdTh_CcIs_norm
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_AdTh_SerOf_norm
import Theorems.hex_c6.hex_8f.Thm_GlobalTheory_ArcConst_exists_const
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_aa.hex_b2.Thm_GlobalTheory_ClsVal_Const_exists_const
import Theorems.hex_14.hex_3f.Thm_GlobalTheory_ClsVal_exists_const
import Theorems.hex_52.hex_17.Thm_GlobalTheory_Dict_isTheta1_of_reads_generator
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_97.hex_0e.Thm_GlobalTheory_FinWeil_IsHeis_swap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_f5.hex_43.Thm_GlobalTheory_FrameLift_exists_const
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_6f.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTwistColumns_TwistFactorAt_norm
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f8.hex_b8.Thm_GlobalTheory_Mem_Lift_IsKerSys_swap
import Theorems.hex_df.hex_07.Thm_GlobalTheory_OneMapRef_Kappa_exists_const
import Theorems.hex_09.hex_ba.Thm_GlobalTheory_OneMapRef_VacUnit_vac_eq_unit_mul
import Theorems.hex_f7.hex_c3.Thm_GlobalTheory_OneMapRef_oneg_frames
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_86.hex_d3.Thm_GlobalTheory_SW_HAct_mul_mem
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_WeilVacMove_isVacO_om
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.FrameConst
variable {D : D7} {S T : HSp D} {r : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ}
namespace GlobalTheory.OneMapRef.FrameConst
theorem _root_.solution {hr : T.rank = r} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
    (sS : S.SigOK) (sT : T.SigOK) {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) (hη : ∃ η, IsEtaTilde D η)
    (hun : ∀ v ε, NonSplitAt D v ε → UnramAt ε χS ∧ UnramAt ε χT) {q : ℕ} {Z₀ : Fam T} (hZ : IsONeg T q Z₀)
    {ΛT : Lt D.host.E T.rank} (dS : IsSelfDualC S (stdL D.host.E S.rank)) (dT : IsSelfDualC T ΛT)
    {f₀ : WO S T → ℂ} (hf : IsVacO ψ θ S T (fun _ => 1) (cartZ T q Z₀) (stdL D.host.E S.rank : Set _) (ΛT : Set _) f₀)
    {mu : GA D T → ℂ} (hmu : MuVal T χS mu) (hQ : ∀ γ ∈ GQ T, ∀ h, mu (γ * h) = mu h)
    (hlat : ∀ h : GA D T, ∃ LT : Lt D.host.E T.rank, GlobalTheory.Ker.IsAA (latG T h) LT ∧
      GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmt T h) ΛT LT ∧ ∀ u : WO S T,
        u ∈ (latO S T (stdL D.host.E S.rank : Set _) (LT : Set _) fun _ => True) ↔
          ∃ u₀ ∈ (latO S T (stdL D.host.E S.rank : Set _) (ΛT : Set _) fun _ => True), u = actO S T 1 h u₀)
    (U : Unf Xo c σ r) (hσ : GoodEmb c σ) (hU : IsUnf U) (hr1 : 1 ≤ r) (hA : l.A = 1) {t : ℝ}
    (ht : ∀ k τ, (U.X k).c τ = t) (dict : GA D T → Σ k, Frame (U.X k).Ψ r)
    (hpt : ∀ h, IsPt ψ θ S hr U q Z₀ (dict h).1 (dict h).2 h) :
    ∃ cc : U.Comp → ℂ, CUnit cc ∧ FrConst ψ θ S hr om f₀ U dict mu Z₀ cc := by
  letI : Algebra c.F ℂ := σ.toAlgebra
  have key : ∀ k : U.Comp, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ (x : Frame (U.X k).Ψ r) (h : GA D T), IsPt ψ θ S hr U q Z₀ k x h →
      ∀ γ ∈ GQ T, ∀ (g : ℕ) (eT : D.what₂.Tau ≃ (U.X k).Ψ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (U.X k).Λ)
        (idx : Fin g ≃ (U.X k).Ψ × Fin r) (e : Fin g ≃ Lt1 Dw), IsSet ψ θ S T hr (U.X k) eT bas →
        Matched c σ (U.X k) idx e → x = frOf hr eT (mvZ θ (γ * h) Z₀) → ∀ (hx : x ∈ (U.X k).dom)
        (A : AnFib (U.X k) bas idx e x (U.X k).Λ (ptC U k ⟨x, hx⟩)) (th : (Fin g → ℂ) → ℂ),
        A.Reads 1 (ptC U k ⟨x, hx⟩).s th → ∀ w : WO S T, Ker.IsRealPt w →
          om (1, γ * h) f₀ w = a * mu h *
            (Ker.gaussR (U.X k) bas idx x (Ker.zR (U.X k) idx x (rePt θ hr eT w)) *
              ∏ b, th (Ker.zR (U.X k) idx x (rePt θ hr eT w) b)) := by
    intro k
    by_cases hk : ∃ x h, IsPt ψ θ S hr U q Z₀ k x h
    swap
    · exact ⟨1, norm_one, fun x h hp => absurd ⟨x, h, hp⟩ hk⟩
    obtain ⟨x₀, h₀, γ₀, hγ₀, g₀, eT, bas₀, idx₀, e₀, hx₀, hS, hm₀, rfl, hsd, hL₀, rfl, A₀, th₀, hr₀, hmean⟩ := hk
    obtain ⟨-, -, -, -, hF⟩ := oneg_frames D S T r g₀ hr ψ θ _ eT bas₀ idx₀ hS Z₀ hZ
    have hortho := fun h => (oneg_frames D S T r g₀ hr ψ θ _ eT bas₀ idx₀ hS _ (hF h).1).2.2.1
    have hs₀ := hS.2.2.2.2.2.2.2
    obtain ⟨L₀, a₀, m₀, l₀⟩ := hlat (γ₀ * h₀)
    have hv := GlobalTheory.WeilVacMove.isVacO_om D ψ θ S T χS χT om hW hS.2.1 (fun _ => 1) (fun _ => 1) _ _ _ _ _ _ 1 (γ₀ * h₀)
      (fun τ => by rw [Matrix.one_mul, Matrix.mul_one]) (hF _).2.1 l₀ f₀ hf
    obtain ⟨a, ha, hval⟩ := VacUnit.vac_eq_unit_mul D S T r g₀ hr ψ θ _ eT bas₀ idx₀ hS _ H.w0.isIntegral_coe (hostHalfRoot_add_conj_eq_one H)
      (isRelTraceOneIdempotentModTwo_hostElement H) _ (hF (γ₀ * h₀)).1 L₀ _ hsd (hL₀ ▸ a₀) _ hv th₀
      (isTheta1_of_reads_generator _ H Dw l Xo c r g₀ _ bas₀ idx₀ e₀ _ _ _ A₀ hs₀ hx₀ hsd th₀ hr₀) hmean
    obtain ⟨φ, hφ, hall⟩ := exists_const U hσ hU hr1 hA k (ht k) hsd hS.2.2.2.1 bas₀ idx₀ e₀ hs₀ hm₀
    have hz : Zak ψ θ hr eT bas₀ idx₀ (frOf hr eT (mvZ θ (γ₀ * h₀) Z₀)) (a • φ) (om (1, γ₀ * h₀) f₀) :=
      ⟨hv.2.theta, fun w hw => by
        rw [hval w hw, thR_smul, hall _ hx₀ (hortho _) g₀ bas₀ idx₀ e₀ hs₀ hm₀ A₀ th₀ hr₀]⟩
    refine ⟨a / mu h₀, by rw [norm_div, ha, hmu.norm, div_one], ?_⟩
    rintro x h ⟨γ₁, hγ₁, g₁, eT₁, bas₁, -, -, -, hS₁, -, -, -, hL₁, hx₁, -⟩ γ hγ g eT₂ bas idx e hS₂ hm hx₂ hx A th hth w hw
    have he : ∀ {g' : ℕ} {eT' : D.what₂.Tau ≃ (U.X k).Ψ} {bas' : (Fin g' ⊕ Fin g' → ℤ) ≃ₗ[ℤ] (U.X k).Λ},
        IsSet ψ θ S T hr (U.X k) eT' bas' → eT = eT' := fun h' =>
      Equiv.ext fun ρ => Subtype.ext ((hS.2.2.2.2.2.2.1 ρ).trans (h'.2.2.2.2.2.2.1 ρ).symm)
    obtain rfl := he hS₁
    obtain rfl := he hS₂
    have e1 := frOf_injective hr eT (hx₁.symm.trans hx₂)
    have hfin : (γ * h)⁻¹ * (γ₁ * h) ∈ GfC T := by
      apply (hF _).2.2.2.2.1
      rw [(hF (γ₁ * h)).2.2.1, e1, ← (hF _).2.2.1, inv_mul_cancel]
      exact (hF 1).2.2.2.1 (one_mem _)
    have e2 : γ⁻¹ * γ₁ = 1 := by
      refine eq_one_of_rat hS.2.1 (mul_mem (inv_mem hγ) hγ₁) ?_
      have := (MonoidHom.normal_ker (infHom T)).conj_mem _ hfin h
      rwa [show h * ((γ * h)⁻¹ * (γ₁ * h)) * h⁻¹ = γ⁻¹ * γ₁ by group] at this
    obtain rfl : γ = γ₁ := inv_mul_eq_one.1 e2
    obtain ⟨L₁, a₁, m₁, -⟩ := hlat (γ * h)
    rw [← hL₁] at a₁
    rw [← hL₀] at a₀
    obtain rfl : L₀ = L₁ := le_antisymm (le_of_isAA a₀ a₁) (le_of_isAA a₁ a₀)
    subst hx₂
    rw [om_vac_move idx₀ hS sS sT hW hη hun hZ dS dT hf hmu m₀ m₁ (TensVac.sb_smul a hφ) hz w hw, thR_smul,
      hall _ hx (hortho _) g bas idx e hS₂.2.2.2.2.2.2.2 hm A th hth, hQ _ hγ, hQ _ hγ₀]
    ring
  choose cc hcc hkey using key
  exact ⟨cc, hcc, fun h γ hγ => hkey _ _ h (hpt h) γ hγ⟩
end GlobalTheory.OneMapRef.FrameConst
