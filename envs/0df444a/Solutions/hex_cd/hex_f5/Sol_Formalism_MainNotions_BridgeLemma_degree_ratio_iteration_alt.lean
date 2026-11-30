-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.degree_ratio_iteration_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:34:58.158434+00:00
-- url     : https://prove2.me/submissions/b452d534-febc-4b29-b43c-acf60b3f4de9

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_52.hex_53.Thm_Formalism_MainNotions_BridgeLemma_weighted_sum_norm_le
import Theorems.hex_53.hex_b3.Thm_Formalism_MainNotions_BridgeLemma_l1_distance_sign_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6f.hex_f1.Thm_Formalism_MainNotions_BridgeLemma_one_le_b
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT C0 Cn C1 CDl : ℝ}
    (hA2 : VanishingOnXAndXPlusBranching.adm2 D large₂ C' Cl Cg cb Cu cT CT C0 Cn C1 CDl) (hH0 : Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0)
    (τ : D.what₂.Tau) (w w' : D.what₂.Word) (hTT : HypTT D w w') (θ : ℝ) (hθ : normWin D large₂ C1 θ)
    (W : LocW D.R.k D.R.rS) (hGW : GoodW D τ w w' θ W) (l : ℕ) (hl : l ≤ D.R.rS + 1)
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ) (hμ : IsSection D.R.k D.R.rS W.z W.z' μsec)
    (γ : MatKR D.R.k D.R.rS) (p : Point ℂ (D.R.rS + 1)) (hRel : RelPt D W.z W.z' γ p) (θ' : ℝ)
    (hθ' : normWin D large₂ C1 θ') (νR : Measure (Mt D.R.k D.R.rS)) (hν : RMeas D W γ θ' νR)
    (cf : LocS W → ℝ) (E M : ℝ) (hE : 0 ≤ E) (hM : 0 ≤ M) (hcf : ∀ A, 0 ≤ cf A)
    (hK : ∀ (lam'' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W),
      l1dist lam'' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → GoodS D lam'' A →
      ‖jhUnit D w w' A μsec νR γ‖ ≤ cf A * M)
    (hstep : ∀ (lam'' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W),
      l1dist lam'' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 → GoodS D lam'' A →
      ∀ (I : Finset (Fin (2 * D.R.rS + D.R.k + 1))) (s : ℝ), I.card = l → (s = 1 ∨ s = -1) →
        ∀ A' : LocS W, GoodS D (lam'' + s • epsI I) A' → cf A' ≤ E * cf A) :
    ∀ (j : ℕ) (lam' : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A₀ : LocS W), GoodS D lam' A₀ →
      l1dist lam' (lamD D τ) + (j : ℝ) * l ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 →
      ‖DminN W.z W.z' γ l‖ ^ j * ‖jhUnit D w w' A₀ μsec νR γ‖ ≤
        (large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) * E) ^ j * (cf A₀ * M) := by
  intro j
  induction j with
  | zero =>
    intro lam' A₀ hG hr
    simpa using hK lam' A₀ (by simpa using hr) hG
  | succ j ih =>
    intro lam' A₀ hG hr
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hr0 : l1dist lam' (lamD D τ) ≤ Cn * D.R.k * (D.R.m : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * l := by positivity
      linarith
    obtain ⟨s, hs, H⟩ := hA2 hH0 τ w w' hTT θ hθ W hGW lam' hr0 A₀ hG l hl
    classical
    obtain ⟨a, ha0, hasum, haeq⟩ := H
      (fun I => if h : ∃ A : LocS W, GoodS D (lam' + s • epsI I) A then h.choose else A₀)
      (fun I _ h => by simp only [dif_pos h]; exact h.choose_spec)
    have heq := haeq μsec hμ γ p hRel θ' hθ' νR hν
    have hb0 : 0 < large₂.sc.b := lt_of_lt_of_le one_pos (one_le_b large₂)
    have hB0 : 0 ≤ large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) := Real.rpow_nonneg hb0.le _
    have hc0 := hcf A₀
    calc ‖DminN W.z W.z' γ l‖ ^ (j + 1) * ‖jhUnit D w w' A₀ μsec νR γ‖
        = ‖DminN W.z W.z' γ l‖ ^ j * ‖DminN W.z W.z' γ l • jhUnit D w w' A₀ μsec νR γ‖ := by
          rw [norm_smul]; ring
      _ ≤ large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) *
            ((large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) * E) ^ j * (E * cf A₀ * M)) := by
          rw [heq]
          refine weighted_sum_norm_le _ a _ _ _ _ (by positivity) (by positivity) hasum (fun I hI => ?_)
          have hc : I.card = l := (Finset.mem_filter.1 hI).2
          by_cases hex : ∃ A : LocS W, GoodS D (lam' + s • epsI I) A
          · right
            have hgood : GoodS D (lam' + s • epsI I)
                (if h : ∃ A : LocS W, GoodS D (lam' + s • epsI I) A then h.choose else A₀) := by
              simp only [dif_pos hex]; exact hex.choose_spec
            refine (ih _ _ hgood ?_).trans ?_
            · have h1 := l1_distance_sign_step lam' (lamD D τ) s hs I
              rw [hc] at h1
              push_cast at hr
              linarith
            · have h2 := hstep lam' A₀ hr0 hG I s hc hs _ hgood
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hM) (by positivity)
          · left
            exact ha0 I hc hex
      _ = (large₂.sc.b ^ (CDl * (D.R.m : ℝ) ^ 2) * E) ^ (j + 1) * (cf A₀ * M) := by ring
end Formalism.MainNotions.BridgeLemma
