-- Prove2me | solution 1 for GlobalTheory.SSComplement.cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:27:40.29924+00:00
-- url     : https://prove2.me/submissions/cc58550b-3269-492f-9748-1afc9e6872ed

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_c0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarizedGaloisRep
import Definitions.hex_5d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SecondClosedOfFirstClosed
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyFactorizationSemisimple
import Theorems.hex_16.hex_b9.Thm_GlobalTheory_SSComplement_blockM_inl
import Theorems.hex_c6.hex_a8.Thm_GlobalTheory_SSComplement_blockM_charpoly
import Theorems.hex_01.hex_df.Thm_GlobalTheory_SSComplement_blockM_ss
import Theorems.hex_57.hex_db.Thm_GlobalTheory_SSComplement_diagM_ss
import Theorems.hex_87.hex_6a.Thm_GlobalTheory_SSComplement_diagM_charpoly
import Theorems.hex_c0.hex_ac.Thm_GlobalTheory_SSComplement_prod_Icc_eq_prod_fin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_cb.Thm_GlobalTheory_BlockJumpsCompare_continuous_of_comb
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.SSComplement
namespace GlobalTheory.SSComplement
theorem _root_.solution : ∀ (D : D7), Formalism.MainNotions.SumRepresentations.adm5 D → ∀ (i : D.nd.Loc) (x : D.nd.X i)
    (r : G D.host.E D.nd.Om →* GL (Fin D.R.nV) (D.nd.O i)), IsHeckeGalois D.nd i x r →
    ∀ ρ : G D.host.E D.nd.Om →* GL (Fin D.R.r) (D.nd.O i),
    IsSSRep (mapRep (algebraMap (D.nd.O i) (Kf D.nd i)) ρ) →
    (∀ g, ((r g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)).charpoly =
      ((ρ g : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)).charpoly *
        ∏ c ∈ Finset.Icc 1 D.R.t, (X - C ((D.nd.chi i c g : (D.nd.O i)ˣ) : D.nd.O i))) →
    GlobalTheory.LocalInv.Cont D.nd i ρ := by
  intro D h5 i x r hr ρ hρ hch
  set φ := algebraMap (D.nd.O i) (Kf D.nd i) with hφ
  let χK : Fin D.R.t → G D.host.E D.nd.Om →* (Kf D.nd i)ˣ := fun c =>
    (Units.map φ.toMonoidHom).comp (D.nd.chi i ((c : ℕ) + 1))
  let e0 : Fin D.R.r ⊕ Fin D.R.t ≃ Fin D.R.nV := finSumFinEquiv.trans (finCongr rfl)
  let S := (blockM e0 (mapRep φ ρ) (diagM χK).toHomUnits).toHomUnits
  have hS : IsSSRep S := blockM_ss e0 _ _ hρ (diagM_ss χK)
  have hpoly : ∀ g, ((mapRep φ r g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (Kf D.nd i)).charpoly =
      ((S g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (Kf D.nd i)).charpoly := by
    intro g
    show (((r g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)).map φ).charpoly =
      (blockM e0 (mapRep φ ρ) (diagM χK).toHomUnits g).charpoly
    rw [blockM_charpoly, Matrix.charpoly_map, hch g, Polynomial.map_mul, prod_Icc_eq_prod_fin,
      Polynomial.map_prod]
    show _ = (((ρ g : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)).map φ).charpoly * (diagM χK g).charpoly
    rw [Matrix.charpoly_map, diagM_charpoly]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    simp [χK]
  obtain ⟨Pm, hPm⟩ := h5.2.2.2 (Kf D.nd i) D.R.nV (mapRep φ r) S hr.2.1 hS hpoly
  refine continuous_matrix fun p q => ?_
  refine GlobalTheory.BlockJumpsCompare.continuous_of_comb (D.nd.O_adic i)
    (fun jk : Fin D.R.nV × Fin D.R.nV =>
      ((Pm⁻¹ : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (Kf D.nd i)) (e0 (Sum.inl p)) jk.1 *
        (Pm : Matrix (Fin D.R.nV) (Fin D.R.nV) (Kf D.nd i)) jk.2 (e0 (Sum.inl q)))
    (h := fun jk g => ((r g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)) jk.1 jk.2)
    (fun jk => hr.1.matrix_elem jk.1 jk.2) fun g => ?_
  have e1 : φ (((ρ g : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) (D.nd.O i)) p q) =
      ((S g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (Kf D.nd i)) (e0 (Sum.inl p)) (e0 (Sum.inl q)) := by
    show _ = blockM e0 (mapRep φ ρ) (diagM χK).toHomUnits g (e0 (Sum.inl p)) (e0 (Sum.inl q))
    rw [blockM_inl]
    rfl
  rw [e1, hPm g, Units.val_mul, Units.val_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  show _ = _ * φ (((r g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)) j k)
  change _ * (((r g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) (D.nd.O i)).map φ) j k * _ = _
  rw [Matrix.map_apply]
  ring
end GlobalTheory.SSComplement
