-- Prove2me | solution 1 for GlobalTheory.RowVac.isVacO_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:53:22.898927+00:00
-- url     : https://prove2.me/submissions/d4e39c31-1c78-42d3-8fed-d0fdb8fe3461

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeOrbitVectorsMovedPair
import Definitions.hex_e6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumVectorMovedPair
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_9d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowMovedVacuumEqUnitMulChosen
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f6.hex_f3.Thm_GlobalTheory_InertVac_actO_inv_actO
import Theorems.hex_35.hex_33.Thm_GlobalTheory_Ker_WeakMove_om_dRho
import Theorems.hex_0a.hex_fe.Thm_GlobalTheory_OrientedHeis_compAt_mt_mul_inv
import Theorems.hex_df.hex_0b.Thm_GlobalTheory_OrientedHeis_compAt_mt_of_mem_GfC
import Theorems.hex_b6.hex_38.Thm_GlobalTheory_OrientedHeis_om_dRho
import Theorems.hex_1d.hex_86.Thm_GlobalTheory_RatLattice_actO_inv_actO
import Theorems.hex_3b.hex_92.Thm_GlobalTheory_RatSubst_actO_inv_actO
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_a9.hex_09.Thm_GlobalTheory_Size_sqNormIntegralFundamentalDomain_eq_l2Norm_sq
import Theorems.hex_d0.hex_09.Thm_GlobalTheory_SplitHecke_actO_inv_actO
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_7b.hex_f3.Thm_GlobalTheory_WeilVacMove_actO_inv_actO
import Theorems.hex_5c.hex_2a.Thm_GlobalTheory_WeilVacMove_actO_two_nsmul
import Theorems.hex_12.hex_b6.Thm_GlobalTheory_WeilVacMove_compAt_mt_mul_inv
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO
import Theorems.hex_02.hex_5d.Thm_GlobalTheory_WeilVacMove_om_dRho
import Theorems.hex_d5.hex_a7.Thm_GlobalTheory_WeilVacMove_sqNormIntegralFundamentalDomain_eq_l2Norm_sq
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
open GlobalTheory GlobalTheory.RowVac
set_option synthInstance.maxHeartbeats 400000
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GlobalTheory.ChiGrid.GridData L sc} {U : Set T}
namespace GlobalTheory.RowVac
theorem _root_.solution (W : G.Weil) (p : Pair T) (hp : p.InRange D.R.m) (g : Formalism.L2.Theta.GA D (G.pS p)) (h : Formalism.L2.Theta.GA D (G.pT p))
    (hg : g ∈ GfC (G.pS p)) (hh : h ∈ GfC (G.pT p)) (AS BS : Set (Fin (G.pS p).rank → D.host.E))
    (AT BT : Set (Fin (G.pT p).rank → D.host.E))
    (hact : ∀ w' ∈ latO _ _ BS BT (fun _ => True), ∃ w ∈ latO _ _ AS AT (fun _ => True), actO _ _ g h w = w')
    (f : WO (G.pS p) (G.pT p) → ℂ) (hf : IsVacO W.ψ W.θ _ _ (G.cartS W.cart p) (G.onT W.cart p) AS AT f) :
    IsVacO W.ψ W.θ _ _ (G.cartS W.cart p) (G.onT W.cart p) BS BT (W.om p (g, h) f) := by
  have hW := W.om_is p hp
  unfold IsVacO at hf ⊢
  obtain ⟨hstd, hvac⟩ := hf
  obtain ⟨hθ, hth, hlat, hfock, hnrm⟩ := hvac
  obtain ⟨-, -, -, -, -, hpres, hint, -, -, hunit, -⟩ := hW
  have hth' := hpres (g, h) f hth
  have ⟨_, _, hc, _⟩ := hth
  have ⟨_, _, hc', _⟩ := hth'
  refine ⟨hstd, hθ, hth', ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := hact u hu
    rw [← GlobalTheory.WeilVacMove.actO_two_nsmul, ← hint g h _ f hth, hlat.1 w hw]
  · intro e he u hu hhalf
    obtain ⟨w, hw, rfl⟩ := hact u hu
    have hw' : IsHalf e w := by
      have := GlobalTheory.WeilVacMove.isHalf_actO e g⁻¹ h⁻¹ hhalf
      rwa [GlobalTheory.WeilVacMove.actO_inv_actO] at this
    rw [← hint g h _ f hth, hlat.2 e he w hw hw']
  · intro τ
    have hg1 := GlobalTheory.OrientedHeis.compAt_mt_of_mem_GfC W.θ _ hg τ
    have hh1 := GlobalTheory.OrientedHeis.compAt_mt_of_mem_GfC W.θ _ hh τ
    have hgi : compAt W.θ τ (Formalism.L2.Theta.mt _ g⁻¹) = 1 := by
      have := GlobalTheory.WeilVacMove.compAt_mt_mul_inv W.θ τ _ g
      rwa [hg1, one_mul] at this
    have key : ∀ z', W.om p (g, h) (Formalism.IndefR.Datum.dRho (heisO W.ψ _ _) W.θ τ z' f) =
        Formalism.IndefR.Datum.dRho (heisO W.ψ _ _) W.θ τ z' (W.om p (g, h) f) := by
      intro z'
      have := GlobalTheory.WeilVacMove.om_dRho (W.om_is p hp) hθ g h τ z' hth
      rwa [hh1, hgi, Matrix.one_mul, Matrix.mul_one] at this
    have h0 := hfock τ
    unfold IsFockVacAt at h0 ⊢
    intro z
    have h1 := h0 z
    unfold annih at h1 ⊢
    rw [← key, ← key, ← map_smul, ← map_add, h1, map_zero]
  · refine ⟨hnrm.1, fun a ha => ?_⟩
    have h1 : nrm2 a.1 a.2 f = 1 := hnrm.2 a ha
    show nrm2 a.1 a.2 _ = 1
    unfold IsCovolOne at ha
    obtain ⟨hμ, hF, -⟩ := ha
    rw [GlobalTheory.WeilVacMove.sqNormIntegralFundamentalDomain_eq_l2Norm_sq _ _ hc] at h1
    rw [GlobalTheory.WeilVacMove.sqNormIntegralFundamentalDomain_eq_l2Norm_sq _ _ hc', hunit a.1 a.2 hμ hF (g, h) f hth]
    exact h1
end GlobalTheory.RowVac
