-- Prove2me | solution 1 for GlobalTheory.OverLat.exists_overLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:56.900899+00:00
-- url     : https://prove2.me/submissions/73acfb4b-4530-4030-a66e-c71f52cfabaa

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
import Definitions.hex_97.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLatticeVectorApproxAllFinitePlacesStatement
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsExtra
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSplittingOfCharacter
import Definitions.hex_8b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAddEquivField
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSecondFunctional
import Definitions.hex_ae.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemIff
import Definitions.hex_71.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemRangeBcOfTransposeMulEqOne
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
import Theorems.hex_af.hex_7d.Thm_GlobalTheory_OverLat_loc_mem
import Theorems.hex_1a.hex_9d.Thm_GlobalTheory_OverLat_locLat_mono
import Theorems.hex_b0.hex_bf.Thm_GlobalTheory_OverLat_mem_of_count
import Theorems.hex_f4.hex_71.Thm_P2M_GlobalTheory_OverLat_prPbar_e__a4d15927564b
import Theorems.hex_09.hex_3f.Thm_GlobalTheory_OverLat_map_smul_vec
import Theorems.hex_25.hex_72.Thm_P2M_GlobalTheory_OverLat_e__add_e__9f33e8900a96
import Theorems.hex_57.hex_a3.Thm_P2M_GlobalTheory_OverLat_e__e__feabd92c8661
import Theorems.hex_8f.hex_24.Thm_P2M_GlobalTheory_OverLat_sig_e__fdcf7cd0df32
import Theorems.hex_b3.hex_2c.Thm_GlobalTheory_OverLat_hform_smul_left
import Theorems.hex_ad.hex_60.Thm_GlobalTheory_OverLat_hform_add_left
import Theorems.hex_3e.hex_cd.Thm_GlobalTheory_OverLat_hform_loc
import Theorems.hex_68.hex_c6.Thm_GlobalTheory_OverLat_localAtT
import Theorems.hex_5a.hex_0e.Thm_GlobalTheory_OverLat_sigR_mem_intV
import Theorems.hex_ff.hex_27.Thm_GlobalTheory_OverLat_dual_loc
import Theorems.hex_7e.hex_87.Thm_GlobalTheory_OverLat_le_dualLb
import Theorems.hex_61.hex_b7.Thm_GlobalTheory_OverLat_nsmul_mem
import Theorems.hex_ab.hex_a2.Thm_GlobalTheory_OverLat_finite_dualLb
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_OverLat_exists_local
import Theorems.hex_50.hex_1c.Thm_GlobalTheory_OverLat_le_overLat
import Theorems.hex_88.hex_47.Thm_GlobalTheory_OverLat_overLat_le
import Theorems.hex_2c.hex_61.Thm_GlobalTheory_OverLat_mem_locLat_overLat
import Theorems.hex_f0.hex_09.Thm_GlobalTheory_OverLat_locLat_dual_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e4.hex_83.Thm_GlobalTheory_T_adelicLatticeCompletion_local_global
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open GlobalTheory GlobalTheory.OverLat
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection GlobalTheory.OverCompare
open scoped TensorProduct
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace GlobalTheory.OverLat
theorem _root_.solution (L : ColLevel R F E sp gp C A clsLat)
    (hpl : Nat.card {v : HeightOneSpectrum (𝓞 F) // (A.T : 𝓞 F) ∈ v.asIdeal} = R.f) :
    ∃ N : Submodule (𝓞 E) (Fin R.k → E), IsOverLattice L N ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (h : (A.T : 𝓞 F) ∈ v.asIdeal), ∃ φ, LocalAtT L N v h φ) ∧
      (∀ v, L.Uloc v ≤ levelVL sp.cm.sig sp.gram0 v N) ∧
      L.U ≤ levelAfL sp.cm.sig sp.gram0 N := by
  choose s hs hfac hε hiso hcard f₂ hsur hk hk2 using exists_local L
  have hcount := mem_of_count (finite_dualLb L) A.T_prime.ne_zero
    (show R.f ≠ 0 by unfold Ranks.f Ranks.n; positivity) (nsmul_mem L) L.Lb_index hpl
    (fun v h => L.fM v h × (intV E v ⧸ primeOf (prPbar (s v h))))
    (fun v h => by rw [Nat.card_prod, L.fM_card, hcard])
    (fun v h => ((L.fT v h).prod (f₂ v h)).toAddMonoidHom) hsur
    (fun v h x hx => Prod.ext (L.fT_L v h x hx) (hk v h x hx))
  let N := overLat L (fun v hv => e₂ (hs v hv))
  have hN := mem_locLat_overLat L (fun v hv => e₂ (hs v hv))
  have hLN : L.Lb ≤ N := le_overLat L _
  have hNL : N ≤ dualLb L := overLat_le L _
  have hfin : Module.Finite (𝓞 E) N := by
    haveI := finite_dualLb L
    exact Module.Finite.of_injective (Submodule.inclusion hNL) (Submodule.inclusion_injective hNL)
  have hspan : Submodule.span E (N : Set (Fin R.k → E)) = ⊤ :=
    top_le_iff.1 (L.Lb_span ▸ Submodule.span_mono hLN)
  have hoff : ∀ v : HeightOneSpectrum (𝓞 F), (A.T : 𝓞 F) ∉ v.asIdeal → locLat v N = locLat v L.Lb :=
    fun v hv => le_antisymm ((locLat_mono v hNL).trans (locLat_dual_le L v hv)) (locLat_mono v hLN)
  obtain ⟨hAd, -, hint⟩ := GlobalTheory.T.adelicLatticeCompletion_local_global F E R.k N hfin
  have hloc : ∀ (v : HeightOneSpectrum (𝓞 F)) (h : (A.T : 𝓞 F) ∈ v.asIdeal), LocalAtT L N v h (s v h) := by
    intro v hv
    obtain ⟨ε, hε⟩ := hε v hv
    obtain ⟨i₁⟩ := hiso v hv
    refine localAtT L N v hv (hs v hv) (hfac v hv) ε hε ?_ (locLat_mono v (le_dualLb L)) ?_ (hN v hv)
    · have hker : (locLat v L.Lb).submoduleOf (locLat v (dualLb L)) =
          LinearMap.ker ((L.fT v hv).prod (f₂ v hv)) := by
        ext x
        exact ⟨fun hx => Prod.ext (L.fT_L v hv x hx) (hk v hv x hx), fun hx => hcount v hv x hx⟩
      exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans
        ((LinearMap.quotKerEquivOfSurjective _ (hsur v hv)).trans (i₁.prodCongr (LinearEquiv.refl _ _)))⟩
    · intro x hx
      refine hcount v hv (e₁ (hs v hv) • x) (Prod.ext ?_ (hk2 v hv _ fun i => ?_))
      · exact ((L.fT v hv).map_smul _ _).trans ((congrArg (e₁ (hs v hv) • ·) hx).trans (smul_zero _))
      · show prPbar (s v hv) ((e₁ (hs v hv) • x.1) i) = 0
        rw [map_smul_vec, prPbar_e₁, zero_mul]
  have hU : ∀ v, L.Uloc v ≤ levelVL sp.cm.sig sp.gram0 v N := by
    intro v
    by_cases hv : (A.T : 𝓞 F) ∈ v.asIdeal
    · obtain ⟨-, -, -, -, -, -, -, -, f, ε, -, -, -, -, -, h⟩ := hloc v hv
      exact fun g hg => ((h g).1 hg).1
    · have : levelVL sp.cm.sig sp.gram0 v N = levelVL sp.cm.sig sp.gram0 v L.Lb :=
        congrArg (level _ _) (hoff v hv)
      rw [this]; exact L.Uloc_lev v
  refine ⟨N, ⟨hfin, hspan, ?_, hLN, hNL, hoff⟩, fun v h => ⟨_, hloc v h⟩, hU, ?_⟩
  · ext y
    constructor
    · intro hy
      refine ⟨Submodule.subset_span fun x hx => hy x (hLN hx), fun v hv => ?_⟩
      have key : ∀ z ∈ locLat v N, hform (sigR sp.cm.sig (v.adicCompletion F))
          (sp.gram0.map (inclE (F := F) (v.adicCompletion F))) z (loc v y) ∈ intV E v := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨x, hx, rfl⟩ := hz
          obtain ⟨a, ha⟩ := hy x hx
          have := hform_loc (σ := sp.cm.sig) (v := v) sp.gram0 x y
          rw [← ha] at this
          exact this ▸ tmul_mem_intV a
        | zero => simp [hform]
        | add x z _ _ hx hz => rw [hform_add_left]; exact add_mem hx hz
        | smul a x _ hx =>
          have : hform (sigR sp.cm.sig (v.adicCompletion F))
              (sp.gram0.map (inclE (F := F) (v.adicCompletion F))) (a • x) (loc v y) =
              sigR sp.cm.sig (v.adicCompletion F) a * hform (sigR sp.cm.sig (v.adicCompletion F))
              (sp.gram0.map (inclE (F := F) (v.adicCompletion F))) x (loc v y) := by
            simp only [hform, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [show (a • x) i = (a : E ⊗[F] v.adicCompletion F) * x i from rfl, map_mul]
            ring
          rw [this]
          exact mul_mem (sigR_mem_intV _ v _ a.2) hx
      refine ((dual_loc L v).2.1 _).2 fun z hz => ?_
      have h1 := key (e₁ (hs v hv) • z) ((hN v hv _).2 ⟨Submodule.smul_mem _ _ hz, by
        rw [e₂_e₁]; exact zero_mem _⟩)
      have h2 := hform_smul_left (sigR sp.cm.sig (v.adicCompletion F))
        (sp.gram0.map (inclE (F := F) (v.adicCompletion F))) (e₁ (hs v hv)) z (loc v y)
      rw [sig_e₁] at h2
      exact h2 ▸ h1
    · intro hy x hx
      refine hint _ fun v => ?_
      rw [← hform_loc]
      by_cases hv : (A.T : 𝓞 F) ∈ v.asIdeal
      · rw [← e₁_add_e₂ (hs v hv) (loc v x), hform_add_left]
        refine add_mem ?_ (((dual_loc L v).1 _).1 (loc_mem v hy.1) _ (hx.2 v hv))
        have h2 := hform_smul_left (sigR sp.cm.sig (v.adicCompletion F))
          (sp.gram0.map (inclE (F := F) (v.adicCompletion F))) (e₁ (hs v hv)) (loc v x) (loc v y)
        rw [sig_e₁] at h2
        exact h2.symm ▸ ((dual_loc L v).2.1 _).1 (hy.2 v hv) _ (loc_mem v hx.1)
      · exact ((dual_loc L v).1 _).1 (loc_mem v hy.1) _ (locLat_dual_le L v hv (loc_mem v hx.1))
  · intro g hg
    obtain ⟨h1, h2⟩ := (L.U_eq g).1 hg
    refine ⟨h1, fun u => ?_⟩
    rw [hAd, hAd]
    refine forall_congr' fun v => ((hU v (h2 v)).2 _).trans ?_
    exact Iff.of_eq (congrArg (· ∈ locLat v N)
      (funext fun i => (RingHom.map_mulVec (prV (E := E) v) g.val u i).symm))
end GlobalTheory.OverLat
