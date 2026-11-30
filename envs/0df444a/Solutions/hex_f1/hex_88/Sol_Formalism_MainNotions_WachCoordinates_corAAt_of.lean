-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.corAAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:06:30.87656+00:00
-- url     : https://prove2.me/submissions/4567b15e-c406-44da-af6f-d54b12fc85a5

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Theorems.hex_31.hex_cc.Thm_Formalism_MainNotions_WachCoordinates_liftA_of_thmE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f7.hex_ae.Thm_Formalism_MainNotions_LocalTheoryWindows_colLeR_of_liftF
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Module
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
variable [Fintype (K →ₐ[Qp] LL)]
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (C : ℝ) (hcfg : AprimeConfig C) (C₁ : ℝ) (hC₁ : 0 ≤ C₁) (hE : ThmEBound C₁)
    (n : ℕ) [NeZero n] (emb : ZMod n → (K₀ →ₐ[Qp] LL)) (v : AddValuation LL (WithTop ℚ))
    (hLift : ThmELiftAt PD (O := O) n emb v) (hsub : JumpsSub PD O emb)
    (hgen : Formalism.MainNotions.LocalTheoryWindows.H1fGeneratorBound PD LL O) (hk : ∃ k : ℕ, lenOl PD (O := O) = (k : ℕ∞)) :
    CorAAt PD (O := O) n emb v (max C (4 * C₁)) := by
  intro hLet hp T₁ T₂ F hGood hT₁ hT₂ hOn r b w S η j typ sz hr hj hn hwin hthick hCb hclus
  have hjR : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hGR : (0 : ℝ) ≤ ((w + S + η : ℕ) : ℝ) + 1 := by positivity
  have hCb' : C * ((j : ℝ) + 1) * (((w + S + η : ℕ) : ℝ) + 1) ≤ b :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hjR) hGR) hCb
  obtain ⟨e, hL, he⟩ := liftA_of_thmE PD C hcfg C₁ hC₁ hE n emb v hLift hLet hp T₁ T₂ F hGood hT₁
    hT₂ hOn (hsub T₁ T₂ F hT₁ hT₂ hOn) b w S η j typ sz hj hn hwin hthick hCb' hclus
  obtain ⟨gens, hspan, hcard⟩ := hgen hLet.1 T₂ hT₂.2.2.2
  obtain ⟨k, hk⟩ := hk
  obtain ⟨mm, k', h1, h2, h3⟩ := Formalism.MainNotions.LocalTheoryWindows.colLeR_of_liftF PD F gens _ e k hk hspan hcard hL
  refine ⟨mm, k', h1, h2, le_trans h3 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg k'))⟩
  have hpR : (1 : ℝ) < PD.p := by
    have : (11 : ℝ) ≤ PD.p := by exact_mod_cast hp
    linarith
  set X : ℝ := (hCor b w S η sz : ℝ) / ((PD.p : ℝ) - 1) ^ (j + 1) +
    (((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) + Real.logb PD.p (hCor b w S η sz : ℝ) with hX
  have hlog : 0 ≤ Real.logb PD.p (hCor b w S η sz : ℝ) := by
    rcases Nat.eq_zero_or_pos (hCor b w S η sz) with h0 | h0
    · rw [h0]; simp
    · exact Real.logb_nonneg hpR (by exact_mod_cast h0)
  have hX0 : 0 ≤ X := by
    have : 0 ≤ (hCor b w S η sz : ℝ) / ((PD.p : ℝ) - 1) ^ (j + 1) :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    positivity
  rw [← hLet.2.2.1, hr]
  push_cast
  have hnr : (0 : ℝ) ≤ ((n : ℝ) + 1) * r := by positivity
  calc ((n : ℝ) + 1) * r * e ≤ ((n : ℝ) + 1) * r * (4 * C₁ * X) :=
        mul_le_mul_of_nonneg_left he hnr
    _ = 4 * C₁ * (((n : ℝ) + 1) * r * X) := by ring
    _ ≤ max C (4 * C₁) * (((n : ℝ) + 1) * r * X) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hnr hX0)
    _ = max C (4 * C₁) * ((n : ℝ) + 1) * r * X := by ring
end Formalism.MainNotions.WachCoordinates
