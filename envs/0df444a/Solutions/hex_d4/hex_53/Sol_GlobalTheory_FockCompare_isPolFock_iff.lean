-- Prove2me | solution 1 for GlobalTheory.FockCompare.isPolFock_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:18:22.431133+00:00
-- url     : https://prove2.me/submissions/e54eab2e-8bba-4fee-84fe-f566be2e645a

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_37.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijectiveStatement
import Definitions.hex_06.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmTypeStatement
import Definitions.hex_45.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChartStatement
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDirectionalDerivFormulaAndSmoothStatement
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CanonicalCommutationRelationsWeylNumberStatement
import Definitions.hex_9d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemOfIsKilledByOperatorProductsVacuumCreationStatement
import Definitions.hex_79.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKilledByOperatorProductsSuccCreationApplyStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompatStatement
import Definitions.hex_e2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanishStatement
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormulaStatement
import Definitions.hex_95.hex_da.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlaceStatement
import Definitions.hex_0a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponentsStatement
import Definitions.hex_09.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HermitianMajorantIsCartanInvolutionAndCommuteIffStatement
import Definitions.hex_80.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NegTraceSymplecticFormComplexStructurePosStatement
import Definitions.hex_13.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ComplexStructureOfInvolutionsPropertiesStatement
import Definitions.hex_bd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSubmoduleThetaFunctionsStatement
import Definitions.hex_5c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLinesStatement
import Definitions.hex_72.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmoothStatement
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeQuasiInvariantAndLevelStatement
import Definitions.hex_5e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroupStatement
import Definitions.hex_37.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SpanRealProjectionRationalPointsEqTopStatement
import Definitions.hex_fd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BddAboveOfSpanningPeriodsStatement
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormThetaFunctionPeriodicRealVariablesStatement
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIffStatement
import Definitions.hex_77.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrameBasisMatrixOrthogonalPropertiesStatement
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JpqMulMonomialEqMulSignDiagonalStatement
import Definitions.hex_eb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSignatureDecompositionDiagonalStatement
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonalStatement
import Definitions.hex_a2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHeisenbergDerivativeLinearOperatorsStatement
import Definitions.hex_43.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelationStatement
import Definitions.hex_1a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqZeroOfCreationEqZeroStatement
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Theorems.hex_5c.hex_21.Thm_GlobalTheory_FockCompare_exists_chart
import Theorems.hex_c8.hex_4c.Thm_GlobalTheory_FockCompare_Chart_omR_skew
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_FockCompare_jR_jR
import Theorems.hex_2a.hex_50.Thm_GlobalTheory_FockCompare_omR_jR
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_FockCompare_Chart_omR_pos
import Theorems.hex_19.hex_6a.Thm_GlobalTheory_FockCompare_isFockCx_sign
import Theorems.hex_36.hex_75.Thm_GlobalTheory_FockCompare_isFockCx_of_sign
import Theorems.hex_bf.hex_f5.Thm_GlobalTheory_FockCompare_Chart_dRho_eq_hD
import Theorems.hex_04.hex_7b.Thm_GlobalTheory_FockCompare_Chart_exists_line
import Theorems.hex_67.hex_81.Thm_GlobalTheory_FockCompare_Chart_isJPair_iff
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_51.hex_c3.Thm_GlobalTheory_FockCompare_Chart_theta_hD
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_FockCompare_Chart_bounded
import Theorems.hex_34.hex_f8.Thm_GlobalTheory_FockCompare_Chart_killed_iff
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c2.hex_be.Thm_GlobalTheory_FockCompare_Chart_continuous_iota
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_FockCompare_Chart_pi_iota
import Theorems.hex_09.hex_8e.Thm_GlobalTheory_FockCompare_Chart_real_iota
import Theorems.hex_0e.hex_bd.Thm_GlobalTheory_FockCompare_RealChart_exists_chart
import Theorems.hex_ab.hex_18.Thm_GlobalTheory_T_canonicalCommutationRelations_weylNumber
import Theorems.hex_ab.hex_15.Thm_GlobalTheory_T_eq_zero_of_hD_sub_I_smul_hD_eq_zero_of_bounded
import Theorems.hex_b2.hex_2c.Thm_GlobalTheory_T_exists_heisenberg_derivative_linear_operators
import Theorems.hex_60.hex_b8.Thm_GlobalTheory_T_exists_submodule_thetaFunctions
import Theorems.hex_40.hex_3a.Thm_GlobalTheory_T_heisenbergDerivative_commutator_relation
import Theorems.hex_f6.hex_26.Thm_GlobalTheory_T_heisenbergDirectionalDeriv_formula_and_smooth
import Theorems.hex_d9.hex_4d.Thm_GlobalTheory_T_isKilledByOperatorProducts_succ_creation_apply
import Theorems.hex_35.hex_b7.Thm_GlobalTheory_T_mem_of_isKilledByOperatorProducts_vacuum_creation
import Theorems.hex_bd.hex_7f.Thm_P2M_GlobalTheory_FockCompare_continuous_pi__ec9aeee47d9b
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
variable {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D}
namespace GlobalTheory.FockCompare
theorem _root_.solution (hθ : IsInfFam θ) (hψ : IsStdChar D ψ (-1)) (hV : V.SigOK) (hW : W.SigOK) {A B}
    {s : InvFam V} {s' : InvFam W} (hA : ∀ τ, Rel V τ (A τ) (s τ)) (hB : ∀ τ, Rel W τ (B τ) (s' τ))
    {f : WA V W → ℂ} (hf : IsThetaFun ψ V W f) : IsPolFock ψ θ V W A B f ↔ f ∈ polFun ψ θ V W s s' := by
  obtain ⟨σ, h⟩ := exists_chart hθ
  have hs := fun τ => ((hA τ).cart hV).1
  have hs' := fun τ => ((hB τ).cart hW).1
  obtain ⟨M, hM⟩ := GlobalTheory.T.exists_submodule_thetaFunctions D ψ V W
  have hform := fun f hf u => (GlobalTheory.T.heisenbergDirectionalDeriv_formula_and_smooth _ _ (iotaW σ V W) (piW θ V W) (omR V W) (h.pi_iota V W) f hf u).1
  obtain ⟨Dop, hD1, hD2, hD3⟩ := GlobalTheory.T.exists_heisenberg_derivative_linear_operators _ _ (iotaW σ V W) (piW θ V W) (omR V W) (h.pi_iota V W) hform M
    (fun f hf => h.sm ((hM f).1 hf)) fun u f hf => (hM _).2 (h.theta_hD hψ ((hM f).1 hf) u)
  have hκ : -(2 * Real.pi * Complex.I : ℂ) ≠ 0 := neg_ne_zero.2 Complex.two_pi_I_ne_zero
  have hcomm : ∀ u v, Dop u * Dop v - Dop v * Dop u =
      (-(2 * Real.pi * Complex.I) * (omR V W u v : ℝ) : ℂ) • (1 : Module.End ℂ M) := fun u v => by
    refine LinearMap.ext fun m => Subtype.ext ?_
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Submodule.coe_sub, hD1, hD1, hD1, hD1,
      GlobalTheory.T.heisenbergDerivative_commutator_relation _ _ (iotaW σ V W) (piW θ V W) (omR V W) (h.pi_iota V W) hform (h.omR_skew V W) _
        (h.sm ((hM _).1 m.2))]
    rfl
  set j := jR V W s s' with hjdef
  obtain ⟨hβ, n, e, lam, hlam, hE⟩ := GlobalTheory.T.canonicalCommutationRelations_weylNumber M _ Dop (omR V W) _ j hD2 hD3 hκ hcomm (h.omR_skew V W)
    (jR_jR hs hs') (omR_jR hs hs') (h.omR_pos hs hs')
  have hann : ∀ L L', IsJPair θ V W s s' L L' → ∀ m : M, ann ψ V W L L' m =
      ((Dop (piW θ V W (L 1)) + Complex.I • Dop (j (piW θ V W (L 1)))) m : M) := fun L L' hp m => by
    obtain ⟨h1, h2, h3⟩ := (h.isJPair_iff s s' L L').1 hp
    rw [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul, hD1, hD1, ← h3,
      ← h.dRho_eq_hD hψ h1, ← h.dRho_eq_hD hψ h2]
    rfl
  have hcre : ∀ L L', IsJPair θ V W s s' L L' → ∀ m : M, cre ψ V W L L' m =
      ((Dop (piW θ V W (L 1)) - Complex.I • Dop (j (piW θ V W (L 1)))) m : M) := fun L L' hp m => by
    obtain ⟨h1, h2, h3⟩ := (h.isJPair_iff s s' L L').1 hp
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub, Submodule.coe_smul, hD1, hD1, ← h3,
      ← h.dRho_eq_hD hψ h1, ← h.dRho_eq_hD hψ h2]
    rfl
  have hpair : ∀ u, ∃ L L', IsJPair θ V W s s' L L' ∧ piW θ V W (L 1) = u := fun u => by
    obtain ⟨L, hL, e1⟩ := h.exists_line u
    obtain ⟨L', hL', e2⟩ := h.exists_line (j u)
    exact ⟨L, L', (h.isJPair_iff s s' L L').2 ⟨hL, hL', by rw [e1, e2]⟩, e1⟩
  have hnil : ∀ (N : ℕ) (m : M), Killed (fun u => Dop u + Complex.I • Dop (j u)) N m →
      (m : WA V W → ℂ) ∈ polFun ψ θ V W s s' := fun N m hm => by
    have := GlobalTheory.T.mem_of_isKilledByOperatorProducts_vacuum_creation _ M (fun u => Dop u + Complex.I • Dop (j u)) (fun u => Dop u - Complex.I • Dop (j u)) n e lam
      hlam hE (Submodule.span ℂ {m : M | IsFockMon ψ θ V W s s' m}) (fun m hm => Submodule.subset_span
        (IsFockMon.vac _ ⟨(hM _).1 m.2, fun L L' hp => by rw [hann L L' hp, hm]; rfl⟩)) (fun u m hm => by
        obtain ⟨L, L', hp, rfl⟩ := hpair u
        refine Submodule.map_span_le _ _ _ |>.2 (fun m' hm' => Submodule.subset_span ?_) (Submodule.mem_map_of_mem hm)
        show IsFockMon ψ θ V W s s' _
        rw [← hcre L L' hp]
        exact IsFockMon.cre L L' _ hp hm') N m hm
    exact Submodule.map_span_le M.subtype _ _ |>.2 (fun m' hm' => Submodule.subset_span hm')
      (Submodule.mem_map_of_mem this)
  constructor
  · rintro ⟨J, hJ, N, hN⟩
    rcases isFockCx_sign h hV hW hA hB hJ with hj | hj
    · exact hnil N ⟨f, (hM f).2 hf⟩ ((h.killed_iff hψ hD1 hJ.cont hJ.real j hj N ⟨f, (hM f).2 hf⟩).1 hN)
    · have hk := (h.killed_iff hψ hD1 hJ.cont hJ.real (-j) hj N ⟨f, (hM f).2 hf⟩).1 hN
      by_cases h0 : ∀ u : RW V W, u = 0
      · have : -j = j := LinearMap.ext fun u => by rw [h0 (j u), h0 ((-j) u)]
        rw [this] at hk
        exact hnil N _ hk
      · obtain ⟨u, hu⟩ := not_forall.1 h0
        obtain ⟨-, n', e', lam', hlam', hE'⟩ := GlobalTheory.T.canonicalCommutationRelations_weylNumber M _ Dop (-omR V W) (2 * Real.pi * Complex.I) (-j) hD2 hD3
          Complex.two_pi_I_ne_zero (fun u v => by rw [hcomm]; simp)
          (fun u v => by simp only [LinearMap.neg_apply]; rw [h.omR_skew])
          (fun u => by simp only [LinearMap.neg_apply, map_neg, neg_neg]; exact jR_jR hs hs' u)
          (fun u v => by simp only [LinearMap.neg_apply, map_neg, neg_neg]; rw [omR_jR hs hs'])
          (fun u hu => by simp only [LinearMap.neg_apply, map_neg, neg_neg]; exact h.omR_pos hs hs' u hu)
        have := GlobalTheory.T.mem_of_isKilledByOperatorProducts_vacuum_creation _ M (fun u => Dop u + Complex.I • Dop ((-j) u)) (fun u => Dop u - Complex.I • Dop ((-j) u))
          n' e' lam' hlam' hE' ⊥ (fun m hm => by
            rw [Submodule.mem_bot]
            refine Subtype.ext (GlobalTheory.T.eq_zero_of_hD_sub_I_smul_hD_eq_zero_of_bounded _ _ (iotaW σ V W) (piW θ V W) (omR V W) (h.pi_iota V W) hform
              (h.omR_skew V W) m (h.sm ((hM _).1 m.2)) (h.bounded hψ ((hM _).1 m.2)) u (j u) (h.omR_pos hs hs' u hu) ?_)
            have h3 : (Dop u + Complex.I • Dop ((-j) u)) m = 0 := hm u
            have h2 : Dop ((-j) u) = -Dop (j u) := by
              have := hD3 (-1) (j u)
              rw [neg_one_smul] at this
              rw [LinearMap.neg_apply, this]; simp
            rw [h2] at h3
            have h1 := congrArg Subtype.val h3
            simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_neg, Submodule.coe_add,
              Submodule.coe_neg, Submodule.coe_smul, hD1] at h1
            rw [sub_eq_add_neg]
            exact h1)
          (fun i m hm => by rw [(Submodule.mem_bot _).1 hm, map_zero]; exact Submodule.zero_mem _) N _ hk
        have hf0 : f = 0 := congrArg Subtype.val ((Submodule.mem_bot _).1 this)
        rw [hf0]
        exact Submodule.zero_mem _
  · intro hp
    let J : WA V W →+ WA V W := (iotaW σ V W).comp (j.toAddMonoidHom.comp (piW θ V W))
    have hc : Continuous J := (h.continuous_iota V W).comp
      (j.continuous_of_finiteDimensional.comp (continuous_pi' hθ V W))
    have hr : ∀ x, IsRealW V W x → IsRealW V W (J x) := fun x _ => h.real_iota V W _
    have hj : ∀ x, IsRealW V W x → piW θ V W (J x) = j (piW θ V W x) := fun x _ => h.pi_iota V W _
    refine ⟨J, isFockCx_of_sign h hV hW hA hB hc hr (Or.inl rfl)
      (fun x hx τ => by rw [one_smul]; exact congrFun (hj x hx) τ), ?_⟩
    have hle : polFun ψ θ V W s s' ≤ (nilSub fun u => Dop u + Complex.I • Dop (j u)).map M.subtype := by
      refine Submodule.span_le.2 fun g hg => ?_
      induction hg with
      | vac g hg =>
        refine ⟨⟨g, (hM g).2 hg.1⟩, ⟨1, fun l hl => ?_⟩, rfl⟩
        obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 hl
        obtain ⟨L, L', hp, rfl⟩ := hpair u
        exact Subtype.ext ((hann L L' hp ⟨g, (hM g).2 hg.1⟩).symm.trans (hg.2 L L' hp))
      | cre L L' g hp _ ih =>
        obtain ⟨m, ⟨N, hN⟩, rfl⟩ := ih
        exact ⟨_, ⟨N + 1, GlobalTheory.T.isKilledByOperatorProducts_succ_creation_apply _ M _ _ (fun u => hβ u (piW θ V W (L 1))) N m hN⟩, (hcre L L' hp m).symm⟩
    obtain ⟨m, ⟨N, hN⟩, rfl⟩ := hle hp
    exact ⟨N, (h.killed_iff hψ hD1 hc hr j hj N m).2 hN⟩
end GlobalTheory.FockCompare
