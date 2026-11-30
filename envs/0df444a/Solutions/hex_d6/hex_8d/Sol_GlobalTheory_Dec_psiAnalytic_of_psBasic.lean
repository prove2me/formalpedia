-- Prove2me | solution 1 for GlobalTheory.Dec.psiAnalytic_of_psBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:18:55.178893+00:00
-- url     : https://prove2.me/submissions/d490b3b4-702a-4517-b605-15397001a0cb

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
import Theorems.hex_22.hex_b4.Thm_GlobalTheory_Dec_PsiAn_analyticAt_posPart
import Theorems.hex_a2.hex_95.Thm_GlobalTheory_Dec_PsiAn_analyticAt_unitPart
import Theorems.hex_b9.hex_29.Thm_GlobalTheory_Dec_PsiAn_unitPart_mem
import Theorems.hex_92.hex_2f.Thm_GlobalTheory_Dec_PsiAn_projJ_of_comm
import Theorems.hex_b6.hex_c5.Thm_GlobalTheory_Dec_PsiAn_analyticAt_comp_projJ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cf.hex_10.Thm_Formalism_REAL_indefinite_unitary_preserves_form
import Theorems.hex_61.hex_9c.Thm_GlobalTheory_Dec_posPart_posDef_sq
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_SCV_analyticAt_of_differentiableOn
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
open Matrix Filter Formalism.MainNotions.S Formalism.REAL
open scoped InnerProductSpace ComplexOrder ContDiff Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec
open PsiAn
namespace GlobalTheory.Dec
theorem _root_.solution (hB : PsBasic) : PsiAnalytic := by
  unfold PsiAnalytic
  intro n ε lam W _ _ τ w hlam htau u v g hg
  obtain ⟨hUo, hPD, hpsd, -⟩ := hB n ε lam W τ w hlam htau
  have : FiniteDimensional ℂ W := htau.1
  have hJ : Formalism.REAL.inUJ ε g := hg
  have hgu : IsUnit g := (indefinite_unitary_preserves_form hJ).2
  have hpd := (posPart_posDef_sq hgu).1
  set b := stdOrthonormalBasis ℂ W with hbdef
  refine ⟨fun z => ∑ i, ⟪u, τ (projJ ε (Matrix.of z * (posPart (Matrix.of z))⁻¹)) (b i)⟫_ℂ *
      ⟪b i, ps ε lam τ w (posPart (Matrix.of z)) v⟫_ℂ, ?_, ?_⟩
  · have hofz : AnalyticAt ℝ (fun z : Fin n → Fin n → ℂ => Matrix.of z) (fun i j => g i j) :=
      (((ofL n : (Fin n → Fin n → ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ).restrictScalars ℝ)).analyticAt _
    have hk : AnalyticAt ℝ (fun z : Fin n → Fin n → ℂ =>
        Matrix.of z * (posPart (Matrix.of z))⁻¹) (fun i j => g i j) :=
      AnalyticAt.comp (g := fun M : Matrix (Fin n) (Fin n) ℂ => M * (posPart M)⁻¹)
        (f := fun z : Fin n → Fin n → ℂ => Matrix.of z) (analyticAt_unitPart hgu) hofz
    have hp : AnalyticAt ℝ (fun z : Fin n → Fin n → ℂ => (ofL n).symm (posPart (Matrix.of z)))
        (fun i j => g i j) :=
      AnalyticAt.comp (f := fun z : Fin n → Fin n → ℂ => posPart (Matrix.of z))
        ((((ofL n).symm : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → Fin n → ℂ)).restrictScalars ℝ).analyticAt _)
        (AnalyticAt.comp (g := posPart) (f := fun z : Fin n → Fin n → ℂ => Matrix.of z)
          (analyticAt_posPart hgu) hofz)
    have hkK := unitPart_mem hg
    have hkKC : g * (posPart g)⁻¹ ∈ KC ε := by
      show IsUnit (g * (posPart g)⁻¹) ∧ g * (posPart g)⁻¹ * Jm ε = Jm ε * (g * (posPart g)⁻¹)
      refine ⟨⟨⟨g * (posPart g)⁻¹, star (g * (posPart g)⁻¹),
        Matrix.mem_unitaryGroup_iff.1 hkK.1, Matrix.mem_unitaryGroup_iff'.1 hkK.1⟩, rfl⟩, hkK.2⟩
    have hp0U : (ofL n).symm (posPart g) ∈ {z : Fin n → Fin n → ℂ | Matrix.of z ∈ U1 ε} :=
      hPD _ hpd
    refine Finset.analyticAt_fun_sum _ (fun i _ => ?_)
    have hA : AnalyticAt ℂ (fun y => ⟪u, τ (projJ ε y) (b i)⟫_ℂ) (g * (posPart g)⁻¹) :=
      analyticAt_comp_projJ (f := fun M => ⟪u, τ M (b i)⟫_ℂ) (htau.2.2.1 u (b i)) hkKC
    have hBd : DifferentiableOn ℂ (fun x : Fin n → Fin n → ℂ => ⟪b i, ps ε lam τ w (Matrix.of x) v⟫_ℂ)
        {z | Matrix.of z ∈ U1 ε} :=
      (innerSL ℂ (b i)).differentiable.comp_differentiableOn (hpsd.clm_apply (differentiableOn_const v))
    have hBa : AnalyticAt ℂ (fun x : Fin n → Fin n → ℂ => ⟪b i, ps ε lam τ w (Matrix.of x) v⟫_ℂ)
        ((ofL n).symm (posPart g)) :=
      GlobalTheory.SCV.analyticAt_of_differentiableOn hBd (hUo.mem_nhds hp0U)
    exact (AnalyticAt.comp (f := fun z : Fin n → Fin n → ℂ => Matrix.of z * (posPart (Matrix.of z))⁻¹)
      hA.restrictScalars hk).mul
      (AnalyticAt.comp (f := fun z : Fin n → Fin n → ℂ => (ofL n).symm (posPart (Matrix.of z)))
        hBa.restrictScalars hp)
  · refine Filter.Eventually.of_forall (fun z hz => ?_)
    have hc := (unitPart_mem hz).2
    simp only [Psi, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← b.sum_repr' (ps ε lam τ w (posPart (Matrix.of z)) v)]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, inner_smul_right, projJ_of_comm hc]
    exact mul_comm _ _
end GlobalTheory.Dec
