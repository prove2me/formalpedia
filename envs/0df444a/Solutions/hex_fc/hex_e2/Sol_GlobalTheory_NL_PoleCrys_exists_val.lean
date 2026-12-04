-- Prove2me | solution 1 for GlobalTheory.NL.PoleCrys.exists_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:02:17.850746+00:00
-- url     : https://prove2.me/submissions/e9923c61-1dd5-45db-a72f-f3251bfd353a

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChiGamPowNeOne
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesDataLevIsExpansionAtZeta
import Definitions.hex_2a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxUnramifiedActsOnLetterIdempotentImage
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
import Definitions.hex_31.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachModulePeriodMapToBcris
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachLatticeMatricesGammaPhi
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvaluationConvergentSeriesBcris
import Definitions.hex_5b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBeta
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_b0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulLeft
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_33.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCocycleSolutionConv
import Definitions.hex_2e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrob
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZgFormulaStatement
import Definitions.hex_76.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrCocyclePolesFrobeniusQCrystalline
import Theorems.hex_b1.hex_df.Thm_GlobalTheory_NL_PoleCrys_div_unit
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_NL_PoleCrys_val_sum
import Theorems.hex_2e.hex_07.Thm_GlobalTheory_NL_PoleCrys_jD_smulA
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_a4.hex_98.Thm_GlobalTheory_Cyc_Cont_Bd_pow
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_4f.hex_4e.Thm_GlobalTheory_ExpImage_Lifts_unique
import Theorems.hex_30.hex_e5.Thm_GlobalTheory_HWL_Cmp_PerMap_Val_smul
import Theorems.hex_00.hex_21.Thm_GlobalTheory_HWL_Cmp_PerMap_Val_unique
import Theorems.hex_6a.hex_55.Thm_GlobalTheory_HWL_Cmp_map_actS
import Theorems.hex_2d.hex_b2.Thm_GlobalTheory_HWL_Disc_Ev_smul
import Theorems.hex_22.hex_5e.Thm_GlobalTheory_HWL_Disc_Ev_unique
import Theorems.hex_cf.hex_6b.Thm_GlobalTheory_HWL_SandProof_jD_smulA
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_HlCoc_sndHom_apply
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_28.hex_af.Thm_GlobalTheory_NL_FrobDenom_jD_smulA
import Theorems.hex_26.hex_86.Thm_GlobalTheory_NL_WCont_Bded_pow
import Theorems.hex_59.hex_9a.Thm_GlobalTheory_Sandwich_jD_smulA
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_c6.hex_08.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_0e946f350aa0
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.HlCoc.sndHom_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.PerMap
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.PoleCrys
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {s : ℕ} {Γ : WGam PD LL O v n s} {R : WSer Γ}
variable {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
    {β : RA →+* LL ⊗[Qp] B} {hβ : ∀ (o : O) (r : RA), β (o • r) = algebraMap O LL o • β r}
    {inclR : RA →ₐ[O] RW}
variable {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA} {I : WIo R RA RW inclR φR gR πA} (E : WEt I)
namespace GlobalTheory.NL.PoleCrys
theorem _root_.solution (hinj : Function.Injective inclR) (gA : G → (RA →ₐ[O] RA))
    (hg1 : ∀ g r, inclR (gA g r) = gR g (inclR r))
    (hg2 : ∀ g r, β (gA g r) =
      Algebra.TensorProduct.map (AlgHom.id Qp LL) ((PD.actB g).toAlgHom.restrictScalars Qp) (β r))
    {tS zS : BdR} (Dc : Disc R (β.comp I.io.toRingHom) tS zS) (T : LocLat G Qp LL O) {ι : Type} [Fintype ι]
    (e : ι → E.DD T) (he : ∀ j, ∃ x, Val β hβ inclR T (E.jD T (e j)) x) (Gm : Γ.Gam → Matrix ι ι (LetA O n))
    (h5 : ∀ g j, E.γD T g (e j) = ∑ i, Gm g i j • e i) (w : ι → LetA LL n) (p : ℕ)
    (hC : ∀ j, (Dc.t : LetA LL n) ^ p * w j ∈ Dc.C) :
    ∃ w' : T.V ⊗[Qp] B, ∀ (g : G) (z' : ι → LetA O n),
      (((Gm (Γ.resΓ g)).map (toL O LL n)).mulVec (fun j => γL R (Γ.resΓ g) (w j)) =
        w + fun j => toL O LL n (z' j)) →
      Val β hβ inclR T (E.jD T (∑ i, z' i • e i)) (actVB PD T.ρ g w' - w') := by
  choose x hx using he
  have hval : ∀ c : ι → LetA O n, Val β hβ inclR T (E.jD T (∑ i, c i • e i))
      (∑ i, actS T.V B (β (I.io (c i))) (x i)) := by
    intro c
    rw [map_sum]
    refine val_sum _ _ _ fun i => ?_
    rw [jD_smulA]
    exact (hx i).smul _
  let a : ι → ↥Dc.C := fun j => ⟨_, hC j⟩
  have hτ : IsUnit (Dc.J Dc.t ^ p) := by
    rw [Dc.periodDiscJ_tateElement]
    exact (Dc.tb_unit.map (Algebra.TensorProduct.includeRight : B →ₐ[Qp] LL ⊗[Qp] B)).pow p
  obtain ⟨w', hw'⟩ := ((Module.End.isUnit_iff _).mp (hτ.map (actS T.V B))).2
    (∑ j, actS T.V B (Dc.J (a j)) (x j))
  refine ⟨w', fun g z' hz => ?_⟩
  letI : Module (LL ⊗[Qp] B) (T.V ⊗[Qp] B) := Module.compHom _ (actS (LL := LL) T.V B).toRingHom
  have key := div_unit
    (Algebra.TensorProduct.map (AlgHom.id Qp LL) ((PD.actB g).toAlgHom.restrictScalars Qp)).toRingHom
    (actVB PD T.ρ g).toAddMonoidHom
    (fun s m => map_actS (T.ρ g) ((PD.actB g).toAlgHom.restrictScalars Qp) s m) x
    (fun i j => β (I.io (Gm (Γ.resΓ g) i j))) (fun j => by
      refine Val.unique hinj ?_ (hval fun i => Gm (Γ.resΓ g) i j)
      rw [← h5, E.jD_act]
      exact Val.map (T.ρ g) (T.actT g) (fun _ => rfl) (gA g) (gR g) _ (hg1 g) (hg2 g) (hx j))
    (Dc.J Dc.t ^ p) hτ (fun j => Dc.J (a j)) (fun i => β (I.io (z' i))) (fun i => by
      have e1 : Dc.t ^ p * ∑ j, (⟨_, Dc.toL_mem (Gm (Γ.resΓ g) i j)⟩ : ↥Dc.C) *
            ⟨γL R (Γ.resΓ g) (a j), Dc.γ_mem _ _ (a j).2⟩ =
          (⟨γL R (Γ.resΓ g) Dc.t, Dc.γ_mem _ _ Dc.t.2⟩ : ↥Dc.C) ^ p *
            (a i + Dc.t ^ p * ⟨_, Dc.toL_mem (z' i)⟩) := by
        apply Subtype.ext
        have h := congrFun hz i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply] at h
        have h' : ∑ j, toL O LL n (Gm (Γ.resΓ g) i j) * γL R (Γ.resΓ g) ((Dc.t : LetA LL n) ^ p * w j) =
            γL R (Γ.resΓ g) Dc.t ^ p * (w i + toL O LL n (z' i)) := by
          rw [← h, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_pow]
          ring
        simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finset_sum,
          AddMemClass.coe_add, a, h']
        ring
      have e2 := congrArg Dc.J e1
      simp only [map_mul, map_pow, map_sum, map_add, Dc.J_toL, Dc.J_γ] at e2
      rw [map_pow]
      exact e2) w' hw'
  have key' : actVB PD T.ρ g w' - w' = ∑ i, actS T.V B (β (I.io (z' i))) (x i) := key
  rw [key']
  exact hval z'
end GlobalTheory.NL.PoleCrys
