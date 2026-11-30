-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.exists_Om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:56:12.329155+00:00
-- url     : https://prove2.me/submissions/70245e02-a2c9-47de-942d-463eedb4142a

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Theorems.hex_49.hex_e6.Thm_GlobalTheory_CompanionTheory_FcConcT_sob_memLp
import Theorems.hex_eb.hex_65.Thm_GlobalTheory_CompanionTheory_FcConcT_om_congr
import Theorems.hex_54.hex_b7.Thm_P2M_GlobalTheory_CompanionTheory_FcConcT_cls_zero__8c17951490a5
import Theorems.hex_45.hex_96.Thm_GlobalTheory_CompanionTheory_FcConcT_sob_zero
import Theorems.hex_71.hex_fb.Thm_GlobalTheory_CompanionTheory_FcConcT_msob_rep
import Theorems.hex_73.hex_01.Thm_GlobalTheory_CompanionTheory_FcConcT_cls_om_comb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3e.hex_4b.Thm_GlobalTheory_CompanionTheory_FcCls_cls_add_smul
import Theorems.hex_42.hex_66.Thm_GlobalTheory_CompanionTheory_FcCls_cls_congr
import Theorems.hex_7e.hex_47.Thm_GlobalTheory_CompanionTheory_FcCls_cls_unique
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
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.FcConcT
theorem _root_.solution (hLg : LgFacts) (hU : Unimod) (hR : RCalc) (hOps : SobOps) (hCpt : CptSob)
    (hOm : OmFormula) :
    ∃ Ω : Msob μ V →ₗ[ℂ] Msob μ V, ∀ (f : Mat n → V) (hf : cls μ f ∈ Msob μ V), Sob μ f →
      (Ω ⟨cls μ f, hf⟩ : Lp V 2 μ) = cls μ (Om f) := by
  have inM : ∀ f : Mat n → V, Sob μ f → cls μ f ∈ Msob μ V :=
    fun f h => Submodule.subset_span ⟨f, h, rfl⟩
  have rep : ∀ x : Msob μ V, ∃ f, Sob μ f ∧ cls μ f = (x : Lp V 2 μ) :=
    fun x => msob_rep hLg hU hR hOps hCpt x.2
  choose r hr hc using rep
  have key : ∀ (x : Msob μ V) (f : Mat n → V), Sob μ f → cls μ f = (x : Lp V 2 μ) →
      cls μ (Om (r x)) = cls μ (Om f) := by
    intro x f hf e
    refine cls_congr μ (om_congr hOm (hr x).1 hf.1 ?_)
    exact cls_unique μ (hr x).1.continuousOn hf.1.continuousOn (sob_memLp (hr x)) (sob_memLp hf)
      ((hc x).trans e.symm)
  have omS : ∀ f : Mat n → V, Sob μ f → Sob μ (Om f) :=
    fun f hf => (hOps n μ V hLg hU hR f hf).1
  have comb : ∀ (a : ℂ) (f f' : Mat n → V), Sob μ f → Sob μ f' → Sob μ (a • f + f') :=
    fun a f f' hf hf' => ((hOps n μ V hLg hU hR f hf).2.2.2.1 a f' hf').1
  have h0 := sob_zero (μ := μ) (V := V) (n := n) hLg hR hCpt
  have hz : cls μ (Om (0 : Mat n → V)) = 0 := by
    have := cls_om_comb hLg hU hR hOps (1 : ℂ) h0 h0
    simpa using this
  refine ⟨{ toFun := fun x => ⟨cls μ (Om (r x)), inM _ (omS _ (hr x))⟩, map_add' := ?_,
            map_smul' := ?_ }, ?_⟩
  · intro x y
    apply Subtype.ext
    change cls μ (Om (r (x + y))) = cls μ (Om (r x)) + cls μ (Om (r y))
    have e : cls μ ((1 : ℂ) • r x + r y) = ((x + y : Msob μ V) : Lp V 2 μ) := by
      rw [cls_add_smul μ 1 (sob_memLp (hr x)) (sob_memLp (hr y)), hc, hc, one_smul]
      rfl
    rw [key (x + y) _ (comb _ _ _ (hr x) (hr y)) e, cls_om_comb hLg hU hR hOps 1 (hr x) (hr y),
      one_smul]
  · intro a x
    apply Subtype.ext
    change cls μ (Om (r (a • x))) = a • cls μ (Om (r x))
    have e : cls μ (a • r x + 0) = ((a • x : Msob μ V) : Lp V 2 μ) := by
      rw [cls_add_smul μ a (sob_memLp (hr x)) (sob_memLp h0), hc, cls_zero', add_zero]
      rfl
    rw [key (a • x) _ (comb _ _ _ (hr x) h0) e, cls_om_comb hLg hU hR hOps a (hr x) h0, hz,
      add_zero]
  · intro f hf hs
    exact key _ f hs rfl
end GlobalTheory.CompanionTheory.FcConcT
