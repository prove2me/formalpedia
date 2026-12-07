-- Prove2me | solution 1 for GlobalTheory.MixedCell.isIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:38:46.788595+00:00
-- url     : https://prove2.me/submissions/29b3922e-a734-4ab0-89c9-013492243674

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_cd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicStatement
import Definitions.hex_ba.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRightStatement
import Definitions.hex_47.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeftStatement
import Definitions.hex_94.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRightStatement
import Definitions.hex_1e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationLeftStatement
import Definitions.hex_7b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationRightStatement
import Definitions.hex_72.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationSwapLeftStatement
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationSwapRightStatement
import Definitions.hex_6b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetPairInducedNontrivialStatement
import Definitions.hex_9b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducible
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_65.hex_ba.Thm_GlobalTheory_CentralExponent_exists_nabs_lt_one
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_26.hex_69.Thm_GlobalTheory_GLp_ParInd_InQ_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_cb.hex_15.Thm_GlobalTheory_LocGL_SupportRing_Pos_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_32.hex_07.Thm_GlobalTheory_Published_BernsteinUnitaryProductIrreducible_detRep_hyp
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_3f.hex_8f.Thm_GlobalTheory_T_det_pair_induced_nontrivial
import Theorems.hex_11.hex_55.Thm_GlobalTheory_T_irreducible_restriction_mirabolic
import Theorems.hex_b1.hex_ce.Thm_GlobalTheory_T_irreducible_restriction_mirabolic_right
import Theorems.hex_2d.hex_e6.Thm_GlobalTheory_T_jacquet_characteristic_polynomial_left
import Theorems.hex_86.hex_88.Thm_GlobalTheory_T_jacquet_characteristic_polynomial_right
import Theorems.hex_8e.hex_34.Thm_GlobalTheory_T_jacquet_det_pair_filtration_left
import Theorems.hex_ef.hex_f7.Thm_GlobalTheory_T_jacquet_det_pair_filtration_right
import Theorems.hex_1d.hex_81.Thm_GlobalTheory_T_jacquet_det_pair_filtration_swap_left
import Theorems.hex_79.hex_73.Thm_GlobalTheory_T_jacquet_det_pair_filtration_swap_right
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_8b.hex_15.Thm_P2M_GlobalTheory_SmGL_isSmooth_prod__6cb49fe9213d
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.MixedCell
open GlobalTheory.Published
namespace GlobalTheory.MixedCell
theorem _root_.solution : GlobalTheory.Published.GeometricLemmaFiltration → GlobalTheory.Published.BernsteinZelevinskyFiniteness →
    GlobalTheory.Published.BernsteinUnitaryProductIrreducible →
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x y : ℕ), x ≠ y → ∀ (α β : kˣ →* ℂˣ), IsSmoothChar α → IsSmoothChar β →
    (∀ t, ‖((α t : ℂˣ) : ℂ)‖ = 1) → (∀ t, ‖((β t : ℂˣ) : ℂ)‖ = 1) →
    (prod₂ (detRep (Fin x) (α * absPow k (1 / 2))) (detRep (Fin y) (β * absPow k (-(1 / 2))))).IsIrreducible ∧
    (prod₂ (detRep (Fin x) (α * absPow k (-(1 / 2)))) (detRep (Fin y) (β * absPow k (1 / 2)))).IsIrreducible := by
  intro hG hBZ hB k _ _ _ _ x y hxy α β hαs hβs hαu hβu
  obtain ⟨ϖ, -, hϖ⟩ := GlobalTheory.CentralExponent.exists_nabs_lt_one k
  set q := GlobalTheory.SplitWeil.nabs k ϖ with hqdef
  have hq0 : 0 < q := nabs_pos' k ϖ
  have hsm : ∀ (γ : kˣ →* ℂˣ) (s : ℂ), IsSmoothChar γ → IsSmoothChar (γ * absPow k s) :=
    fun γ s h => h.mul (isSmoothChar_of_isUnram (isUnram_absPow k s))
  have hnorm : ∀ (γ : kˣ →* ℂˣ) (s : ℂ),
      ‖(((γ * absPow k s) ϖ : ℂˣ) : ℂ)‖ = ‖((γ ϖ : ℂˣ) : ℂ)‖ * q ^ s.re := by
    intro γ s
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, val_absPow,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  have hne : ∀ (γ δ : kˣ →* ℂˣ) (a b : ℝ), ‖((γ ϖ : ℂˣ) : ℂ)‖ = q ^ a → ‖((δ ϖ : ℂˣ) : ℂ)‖ = q ^ b →
      a ≠ b → ((γ ϖ : ℂˣ) : ℂ) ≠ ((δ ϖ : ℂˣ) : ℂ) := by
    intro γ δ a b hγ hδ hab h
    have h1 := congrArg norm h
    rw [hγ, hδ] at h1
    have h2 := congrArg Real.log h1
    rw [Real.log_rpow hq0, Real.log_rpow hq0] at h2
    exact hab (mul_right_cancel₀ (Real.log_neg hq0 hϖ).ne h2)

  have n1 : ∀ (γ : kˣ →* ℂˣ), (∀ t, ‖((γ t : ℂˣ) : ℂ)‖ = 1) → ∀ s : ℂ,
      ‖(((γ * absPow k s) ϖ : ℂˣ) : ℂ)‖ = q ^ s.re := by
    intro γ hγ s; rw [hnorm, hγ, one_mul]
  have n2 : ∀ (γ : kˣ →* ℂˣ), (∀ t, ‖((γ t : ℂˣ) : ℂ)‖ = 1) → ∀ s s' : ℂ,
      ‖((((γ * absPow k s) * absPow k s') ϖ : ℂˣ) : ℂ)‖ = q ^ (s.re + s'.re) := by
    intro γ hγ s s'; rw [hnorm, n1 γ hγ, Real.rpow_add hq0]
  have hx : (x : ℝ) ≠ y := by exact_mod_cast hxy

  have hirr0 : (prod₂ (detRep (Fin (x + 1)) α) (detRep (Fin (y + 1)) β)).IsIrreducible := by
    have h1 := BernsteinUnitaryProductIrreducible.detRep_hyp (k := k) (x + 1) hαs hαu
    have h2 := BernsteinUnitaryProductIrreducible.detRep_hyp (k := k) (y + 1) hβs hβu
    exact hB k (x + 1) (y + 1) ℂ ℂ _ _ h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
  have hα2 := hsm α (1 / 2) hαs
  have hα2' := hsm α (-(1 / 2)) hαs
  have hβ2 := hsm β (1 / 2) hβs
  have hβ2' := hsm β (-(1 / 2)) hβs
  have hpoly : ∀ (z c₁ c₂ : ℂ), z ≠ c₁ → z ≠ c₂ →
      ((Polynomial.X - Polynomial.C c₁) * (Polynomial.X - Polynomial.C c₂)).eval z ≠ 0 := by
    intro z c₁ c₂ h₁ h₂
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C]
    exact mul_ne_zero (sub_ne_zero.2 h₁) (sub_ne_zero.2 h₂)
  constructor
  ·
    have step1 : (prod₂ (detRep (Fin x) (α * absPow k (1 / 2))) (detRep (Fin (y + 1)) β)).IsIrreducible := by
      obtain ⟨hnt, hfl⟩ := GlobalTheory.T.det_pair_induced_nontrivial hBZ (α * absPow k (1 / 2)) β hα2 hβs x (y + 1)
      let e := stdSum (show 1 + (x + (y + 1)) = x + 1 + (y + 1) by omega)
      obtain ⟨N, S, hS, h0, hN, t₀, ⟨φ⟩, hoth⟩ := GlobalTheory.T.jacquet_det_pair_filtration_left hG α β hαs hβs x (y + 1) e ϖ
      refine GlobalTheory.T.irreducible_restriction_mirabolic hG e _ _ (isSmooth_prod₂ _ _) hirr0 (isSmooth_prod₂ _ _) hfl
        (α * absPow k (-(x : ℂ) / 2)) (hsm _ _ hαs) ϖ N S hS h0 hN t₀ φ
        (fun t ht => ⟨_, hne _ _ _ _ (n1 β hβu _) (n1 α hαu _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith)), hoth t ht⟩) ?_
      intro m' _ _ e'
      exact ⟨_, hpoly _ _ _ (hne _ _ _ _ (n1 α hαu _) (n2 α hαu _ _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith)))
        (hne _ _ _ _ (n1 α hαu _) (n1 β hβu _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith))),
        GlobalTheory.T.jacquet_characteristic_polynomial_left hG (α * absPow k (1 / 2)) β hα2 hβs x (y + 1) m' e' ϖ⟩
    obtain ⟨hnt, hfl⟩ := GlobalTheory.T.det_pair_induced_nontrivial hBZ (α * absPow k (1 / 2)) (β * absPow k (-(1 / 2))) hα2 hβ2' x y
    let e := stdSum (show x + y + 1 = x + (y + 1) by omega)
    obtain ⟨N, S, hS, h0, hN, t₀, ⟨φ⟩, hoth⟩ := GlobalTheory.T.jacquet_det_pair_filtration_swap_right hG (α * absPow k (1 / 2)) β hα2 hβs x y e ϖ
    refine GlobalTheory.T.irreducible_restriction_mirabolic_right hG e _ _ (isSmooth_prod₂ _ _) step1 (isSmooth_prod₂ _ _) hfl
      (β * absPow k ((y : ℂ) / 2)) (hsm _ _ hβs) ϖ N S hS h0 hN t₀ φ
      (fun t ht => ⟨_, hne _ _ _ _ (n2 α hαu _ _) (n1 β hβu _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith)), hoth t ht⟩) ?_
    intro m' _ _ e'
    exact ⟨_, hpoly _ _ _ (hne _ _ _ _ (n1 β hβu _) (n2 α hαu _ _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith)))
      (hne _ _ _ _ (n1 β hβu _) (n2 β hβu _ _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith))),
      GlobalTheory.T.jacquet_characteristic_polynomial_right hG (α * absPow k (1 / 2)) (β * absPow k (-(1 / 2))) hα2 hβ2' x y m' e' ϖ⟩
  ·
    have step1 : (prod₂ (detRep (Fin (x + 1)) α) (detRep (Fin y) (β * absPow k (1 / 2)))).IsIrreducible := by
      obtain ⟨hnt, hfl⟩ := GlobalTheory.T.det_pair_induced_nontrivial hBZ α (β * absPow k (1 / 2)) hαs hβ2 (x + 1) y
      let e := stdSum (show 1 + (x + 1 + y) = x + 1 + (y + 1) by omega)
      obtain ⟨N, S, hS, h0, hN, t₀, ⟨φ⟩, hoth⟩ := GlobalTheory.T.jacquet_det_pair_filtration_right hG α β hαs hβs (x + 1) y e ϖ
      refine GlobalTheory.T.irreducible_restriction_mirabolic hG e _ _ (isSmooth_prod₂ _ _) hirr0 (isSmooth_prod₂ _ _) hfl
        (β * absPow k (-(y : ℂ) / 2)) (hsm _ _ hβs) ϖ N S hS h0 hN t₀ φ
        (fun t ht => ⟨_, hne _ _ _ _ (n1 α hαu _) (n1 β hβu _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith)), hoth t ht⟩) ?_
      intro m' _ _ e'
      exact ⟨_, hpoly _ _ _ (hne _ _ _ _ (n1 β hβu _) (n1 α hαu _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith)))
        (hne _ _ _ _ (n1 β hβu _) (n2 β hβu _ _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith))),
        GlobalTheory.T.jacquet_characteristic_polynomial_left hG α (β * absPow k (1 / 2)) hαs hβ2 (x + 1) y m' e' ϖ⟩
    obtain ⟨hnt, hfl⟩ := GlobalTheory.T.det_pair_induced_nontrivial hBZ (α * absPow k (-(1 / 2))) (β * absPow k (1 / 2)) hα2' hβ2 x y
    let e := stdSum (show x + y + 1 = x + 1 + y by omega)
    obtain ⟨N, S, hS, h0, hN, t₀, ⟨φ⟩, hoth⟩ := GlobalTheory.T.jacquet_det_pair_filtration_swap_left hG α (β * absPow k (1 / 2)) hαs hβ2 x y e ϖ
    refine GlobalTheory.T.irreducible_restriction_mirabolic_right hG e _ _ (isSmooth_prod₂ _ _) step1 (isSmooth_prod₂ _ _) hfl
      (α * absPow k ((x : ℂ) / 2)) (hsm _ _ hαs) ϖ N S hS h0 hN t₀ φ
      (fun t ht => ⟨_, hne _ _ _ _ (n2 β hβu _ _) (n1 α hαu _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith)), hoth t ht⟩) ?_
    intro m' _ _ e'
    exact ⟨_, hpoly _ _ _ (hne _ _ _ _ (n1 α hαu _) (n2 α hαu _ _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith)))
      (hne _ _ _ _ (n1 α hαu _) (n2 β hβu _ _) (by norm_num <;> first | omega | (intro h; linarith) | (intro h; apply hx; linarith))),
      GlobalTheory.T.jacquet_characteristic_polynomial_right hG (α * absPow k (-(1 / 2))) (β * absPow k (1 / 2)) hα2' hβ2 x y m' e' ϖ⟩
end GlobalTheory.MixedCell
