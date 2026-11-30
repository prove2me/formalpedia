-- Prove2me | solution 1 for Formalism.MainNotions.N.Inst.span_lemma_of_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:48:42.812861+00:00
-- url     : https://prove2.me/submissions/6b402d98-ee66-4c22-8775-d5c825a6737c

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
import Theorems.hex_1e.hex_b5.Thm_Formalism_MainNotions_N_Inst_repF_apply
import Theorems.hex_ce.hex_1e.Thm_Formalism_MainNotions_N_Inst_map_self
import Theorems.hex_be.hex_e3.Thm_Formalism_MainNotions_N_Inst_charpolyRev_map
import Theorems.hex_84.hex_a6.Thm_Formalism_MainNotions_N_Inst_inSpan_tSpan
import Theorems.hex_1e.hex_19.Thm_Formalism_MainNotions_N_Inst_inSpan_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6d.hex_de.Thm_Formalism_NG_blockDet
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_a4.hex_d5.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyApp_charpolyRev_map
import Theorems.hex_c6.hex_47.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_det_poly_statement
import Theorems.hex_34.hex_c9.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_eta_determinant_comparison
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
attribute [local simp] Formalism.NG.epsMap_apply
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
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
open Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.NG
variable (i : N.Loc) {X' : Type} (T' : Subalgebra (N.O i) (X' → N.O i)) (rep : X' → (GE N →* MatN N i))
namespace Formalism.MainNotions.N.Inst
theorem _root_.solution
    (h : ∀ (g : GE N) (k : ℕ), (fun x' => ((rep x' g).charpolyRev).coeff k) ∈ T') :
    CharpolyCoeffsInSubalgebra N i T' rep := by
  constructor
  · intro m a ha d
    obtain ⟨t, ht, hx⟩ := det_poly_statement (N.O i) (N.O i) X' (GE N) (Fin R.nV) T'
      (repF N i rep (N.O i))
      (fun g k => ⟨_, h g k, fun x' => by
        beta_reduce
        rw [repF_apply, map_self]
        rfl⟩)
      m (fun k x' => (a k x').map (algebraMap (N.O i) (N.O i)))
      (fun k => inSpan_tSpan N i T' rep (N.O i) (ha k)) d
    have : (fun x' => MvPolynomial.coeff d (Matrix.det (∑ k,
        (MvPolynomial.X k : MvPolynomial (Fin m) (N.O i)) • (a k x').map MvPolynomial.C))) = t := by
      funext x'
      have := hx x'
      simp only [map_self] at this
      exact this.symm
    rw [this]
    exact ht
  · intro g Θ hΘ
    have hsub : LemmaDetSub.{0, 0, 0} := eta_determinant_comparison det_poly_statement blockDet
    let R'K : Subalgebra (N.O i) (X' → Matrix (Fin R.nV) (Fin R.nV) (KK N i)) :=
      (spanAlg N i T' rep).map (toKfun N i)
    let ΘK : Matrix (Fin g) (Fin g) R'K := fun p q =>
      ⟨toKfun N i (Θ p q), Subalgebra.mem_map.mpr ⟨Θ p q, (inSpan_iff N i T' rep _).mp (hΘ p q), rfl⟩⟩
    obtain ⟨f, hf, hx⟩ := hsub (N.O i) X' (GE N) T' (Fin R.nV) R'K (repF N i rep (KK N i))
      (fun γ k => ⟨_, h γ k, fun x' => by
        change _ = (Matrix.charpolyRev ((rep x' γ).map (algebraMap (N.O i) (KK N i)))).coeff k
        rw [charpolyRev_map, Polynomial.coeff_map]⟩)
      (by
        rintro _ ⟨a, ha, rfl⟩
        exact inSpan_tSpan N i T' rep (KK N i) ((inSpan_iff N i T' rep a).mpr ha))
      (Fin g) ΘK
    have : (fun x' => Matrix.det (Matrix.of fun (pa qb : Fin g × Fin R.nV) =>
        Θ pa.1 qb.1 x' pa.2 qb.2)) = f := by
      funext x'
      apply IsFractionRing.injective (N.O i) (KK N i)
      rw [hx x', RingHom.map_det]
      rfl
    rw [this]
    exact hf
end Formalism.MainNotions.N.Inst
