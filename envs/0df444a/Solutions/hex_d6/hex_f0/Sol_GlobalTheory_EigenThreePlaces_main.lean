-- Prove2me | solution 1 for GlobalTheory.EigenThreePlaces.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:42:49.139927+00:00
-- url     : https://prove2.me/submissions/a134ac9e-72b3-42cf-b642-97dc4d1fda04

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_0a.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Cut_BPEq
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d7.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBPEqNF
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_90.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_JetBoundEqualTypesThreePlacesOfXiIntegrableStatement
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TendstoLevelZeroFormCutoffPowMulOfDominationStatement
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroEnergyBoundDecayingCasimirEigenfunctionStatement
import Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivityStatement
import Definitions.hex_5a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliEigenfunctionBoundThreePlaces
import Theorems.hex_96.hex_f0.Thm_GlobalTheory_EigenThreePlaces_exists_isCut0
import Theorems.hex_91.hex_d0.Thm_GlobalTheory_EigenThreePlaces_decay_split
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_da.hex_fa.Thm_Formalism_FourierDecayAlt_P_CutBPEq_ckOn_compSh
import Theorems.hex_de.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutBPEq_ckOn_fpmSh
import Theorems.hex_3d.hex_0c.Thm_Formalism_FourierDecayAlt_P_CutBPEq_ckOn_of_polyOp
import Theorems.hex_95.hex_9d.Thm_Formalism_FourierDecayAlt_P_CutBPEq_fpmSh_eq_fpm
import Theorems.hex_f3.hex_87.Thm_Formalism_FourierDecayAlt_P_CutBPEq_inCC_compSh
import Theorems.hex_37.hex_f1.Thm_Formalism_FourierDecayAlt_P_CutBP_cptCoef_apx
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_3b.hex_27.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_ZOp_comp
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_81.hex_2b.Thm_GlobalTheory_CapelliFoldBound_UnifOp_comp
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_HCXi_LeOne_base
import Theorems.hex_ad.hex_05.Thm_GlobalTheory_T_jetBound_equalTypes_threePlaces_of_xiIntegrable
import Theorems.hex_fd.hex_62.Thm_GlobalTheory_T_latticeSum_of_compactCoefficient_positivity
import Theorems.hex_d3.hex_14.Thm_GlobalTheory_T_levelZeroEnergyBound_decayingCasimirEigenfunction
import Theorems.hex_a9.hex_91.Thm_GlobalTheory_T_tendsto_levelZero_form_cutoff_pow_mul_of_domination


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenThreePlaces
namespace GlobalTheory.EigenThreePlaces
theorem _root_.solution : GlobalTheory.HCXi.BesselXiIntegrable → P5.ThmPActualCpt → NFTopDomAll → ∀ Cb C₃ CΛ C₀ : ℝ, 0 ≤ C₃ → 0 ≤ CΛ → 0 ≤ C₀ → ∃ C₄ Cc : ℝ, ∀ (P : M.Par) (Wp Wq Wqp Wqm : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [NormedAddCommGroup Wqp] [InnerProductSpace ℂ Wqp] [FiniteDimensional ℂ Wqp] [NormedAddCommGroup Wqm] [InnerProductSpace ℂ Wqm] [FiniteDimensional ℂ Wqm] (up up' um um' : ℕ → ℝ) (p : KB.Pl P Wp Wq) (pp : KB.Pl (shP P up up') Wp Wqp) (pm : KB.Pl (shP P um um') Wp Wqm) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Ap : B.Mat P.k P.r → (Wqp →L[ℂ] Wq)) (Am : B.Mat P.k P.r → (Wqm →L[ℂ] Wq)) (ApPt : C.LPt → (Wqp →L[ℂ] Wq)) (AmPt : C.LPt → (Wqm →L[ℂ] Wq)) (b Λ A₀ : ℝ) (n₀ p₀ d : ℕ) (nnp nnm : ℝ → ℝ) (Yp Ym : Finset ℝ) (K N : ℕ), 3 ≤ b → 1 ≤ Λ → Λ ≤ b ^ (CΛ * ((2 * P.r + 2 : ℕ) : ℝ)) → n₀ ≤ 30 * (P.r + 1) ^ 2 + 6 → (p₀ : ℝ) ≤ C₀ * ((P.r : ℝ) + 1) ^ 2 → pp.T.base.z = p.T.base.z → pp.T.base.z' = p.T.base.z' → pm.T.base.z = p.T.base.z → pm.T.base.z' = p.T.base.z' → 3 ≤ K → (P.r + 1) * K ≤ N → (∀ y, 0 < nnp y) → (∀ y, 0 < nnm y) → KB.InDDplus2 (shP P up up') pp.l0 pp.T.base Cb pp.Θ → KB.InDDplus2 (shP P um um') pm.l0 pm.T.base Cb pm.Θ → B.CkOn ⊤ (B.GV P.k P.r) f → (∀ m : ℕ, B.InCC A₀ m f) → CutBPEq.PolyOp d Ap → CutBPEq.PolyOp d Am → Cc * ((P.r : ℝ) + 1) ^ 4 * ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤ A₀ - (((2 * P.r + 2) * p₀ : ℕ) : ℝ) - d → AmapsSh p pp pm f Ap Am ApPt AmPt b n₀ → TBB.RegularityBoundBigCell p f b C₃ (2 * p₀ + n₀) → TBBx5.WaveGrid pp nnp Yp Λ K N → TBBx5.LiftGrid pp nnp Yp Λ K N → TBBx5.WaveGrid pm nnm Ym Λ K N → TBBx5.LiftGrid pm nnm Ym Λ K N → N ≤ 2 * p₀ → ∀ (lam lam' : Fin (2 * P.r + P.k + 1) → ℝ) (cs : ℝ), (∀ y : ℝ, ∀ g ∈ B.GV P.k P.r, Q.CV P.k P.r (y : ℂ) f g = ((∏ s, (y + lam' s) : ℝ) : ℂ) • f g) → (∀ s t, s ≠ t → 2 * cs ≤ |lam s - lam t|) → (∀ s, |lam' s - lam s| + (((2 * P.r + 2) * p₀ + d : ℕ) : ℝ) ≤ cs - 1) → (∀ y : ℝ, ∏ s, (|y + lam s| + cs) ≤ nnp y) → (∀ y : ℝ, ∏ s, (|y + lam s| + cs) ≤ nnm y) → TBB.ThmBpAt p f b C₄ n₀ p₀ := by
  intro hX hP hDom Cb C₃ CΛ C₀ hC₃ hCΛ hC₀
  obtain ⟨C₄, Cc, h⟩ := GlobalTheory.T.jetBound_equalTypes_threePlaces_of_xiIntegrable hX hP Cb C₃ CΛ C₀ hC₃ hCΛ hC₀
  obtain ⟨Cn, hn⟩ := GlobalTheory.T.tendsto_levelZero_form_cutoff_pow_mul_of_domination hX hP hDom Cb
  obtain ⟨-, L2⟩ := GlobalTheory.T.levelZeroEnergyBound_decayingCasimirEigenfunction hX
  obtain ⟨χ, hχ⟩ := exists_isCut0
  refine ⟨C₄, max 3 (max Cc Cn), ?_⟩
  intro P Wp Wq Wqp Wqm _ _ _ _ _ _ _ _ _ _ _ _ up up' um um' p pp pm f Ap Am ApPt AmPt b Λ A₀ n₀ p₀ d
    nnp nnm Yp Ym K N hb hΛ hΛb hn₀ hp₀ hzp hzp' hzm hzm' hK hKN hnnp hnnm hDDp hDDm hf hfA hAp hAm
    hth hAms hreg hWGp hLGp hWGm hLGm hN2 lam lam' cs he hs hc hnp hnm
  obtain ⟨hth1, hth4, hth3⟩ := decay_split Cc Cn _ P.k P.r N hth
  have hth4' : Cn * ((P.r : ℝ) + 1) ^ 4 *
      ((N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3) ≤
      (A₀ - d) - (((2 * P.r + 2) * p₀ : ℕ) : ℝ) := by linarith
  have hA3 : B.AB P.k P.r ≤ A₀ - (((2 * P.r + 2) * p₀ + d : ℕ) : ℝ) := by
    rw [Nat.cast_add]; linarith
  have hLp : LimEvT pp χ (fpmSh pp f Ap p₀) Yp N := by
    have e := fpmSh_eq_fpm pp f Ap p₀
    have k := hn Wp Wqp (shP P up up') pp (fun g => (f g).comp (Ap g)) (A₀ - d) p₀ χ Yp N
      ⟨hχ, hDDp, ckOn_compSh hf (ckOn_of_polyOp hAp), inCC_compSh pp hfA hAp, hth4', hN2⟩
    exact Eq.mpr (congrArg (fun F => LimEvT pp χ F Yp N) e) k
  have hLm : LimEvT pm χ (fpmSh pm f Am p₀) Ym N := by
    have e := fpmSh_eq_fpm pm f Am p₀
    have k := hn Wp Wqm (shP P um um') pm (fun g => (f g).comp (Am g)) (A₀ - d) p₀ χ Ym N
      ⟨hχ, hDDm, ckOn_compSh hf (ckOn_of_polyOp hAm), inCC_compSh pm hfA hAm, hth4', hN2⟩
    exact Eq.mpr (congrArg (fun F => LimEvT pm χ F Ym N) e) k
  have hI5p : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      TBB.BlockGrowthBound pp nnp (apx (D.cutF pp.T.base χ (fpmSh pp f Ap p₀) ε) n) Yp K N := fun ε hε n =>
    GlobalTheory.T.latticeSum_of_compactCoefficient_positivity hP Wp Wqp (shP P up up') pp nnp _ Yp K N Cb hDDp
      (cptCoef_apx (shP P up up') pp.T.base hχ (ckOn_fpmSh pp p₀ hf (ckOn_of_polyOp hAp)) hε n) hnnp
  have hI5m : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      TBB.BlockGrowthBound pm nnm (apx (D.cutF pm.T.base χ (fpmSh pm f Am p₀) ε) n) Ym K N := fun ε hε n =>
    GlobalTheory.T.latticeSum_of_compactCoefficient_positivity hP Wp Wqm (shP P um um') pm nnm _ Ym K N Cb hDDm
      (cptCoef_apx (shP P um um') pm.T.base hχ (ckOn_fpmSh pm p₀ hf (ckOn_of_polyOp hAm)) hε n) hnnm
  exact h P Wp Wq Wqp Wqm up up' um um' p pp pm f Ap Am ApPt AmPt b Λ A₀ n₀ p₀ d
    χ nnp nnm Yp Ym K N hb hΛ hΛb hn₀ hp₀ hzp hzp' hzm hzm' hK hKN hχ hnnp hnnm hDDp hDDm hf hfA hAp hAm
    hth1 hAms hreg hWGp hLGp hWGm hLGm hI5p hI5m hLp hLm
    (L2 Wp Wq Wqp P up up' pp lam lam' cs A₀ p₀ d nnp f Ap Yp N hAp hf hfA he hs hc hA3 hnp)
    (L2 Wp Wq Wqm P um um' pm lam lam' cs A₀ p₀ d nnm f Am Ym N hAm hf hfA he hs hc hA3 hnm)
end GlobalTheory.EigenThreePlaces
