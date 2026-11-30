-- Prove2me | solution 1 for GlobalTheory.BKIntegralToRational.div_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:30.118599+00:00
-- url     : https://prove2.me/submissions/f54bfdfb-3365-49ee-9e6a-71b9df042199

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
import Theorems.hex_c8.hex_c7.Thm_GlobalTheory_BKIntegralToRational_continuous_div_mk
import Theorems.hex_90.hex_44.Thm_GlobalTheory_BKIntegralToRational_toLL_injective
import Theorems.hex_04.hex_01.Thm_GlobalTheory_BKIntegralToRational_continuous_of_crys
import Theorems.hex_44.hex_94.Thm_GlobalTheory_BKIntegralToRational_cocycle_of_crys
import Theorems.hex_68.hex_61.Thm_GlobalTheory_BKIntegralToRational_toOk_injective
import Theorems.hex_ad.hex_d1.Thm_GlobalTheory_BKIntegralToRational_trep_apply
import Theorems.hex_da.hex_0e.Thm_GlobalTheory_BKIntegralToRational_mk_mem_bk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BKIntegralToRational
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ)
variable (ψ : GE D →* (D.ntw.Ok i k)ˣ) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (D.ntw.l i))
  (hψ : ∀ σ ∈ decAt D v, ψ σ = 1)
include hψ
namespace GlobalTheory.BKIntegralToRational
theorem _root_.solution {f : ↥(decAt D v) → Fin D.R.r → D.ntw.O0 i}
    (hf : IsCrysCocycle (D.ntwbr i v hv) (D.loc (D.ntw.l i)) (latT D i s) f) {d : D.ntw.O0 i}
    (hd : d ≠ 0) :
    ∃ z : ReciprocityTheory.Gal.Z1 ((Gen.Trep i s k ψ).comp (decAt D v).subtype),
      (∀ g j, (z : ↥(decAt D v) → Fin D.R.r → KmodO (D.ntw.Ok i k)) g j = Submodule.Quotient.mk
        (algebraMap _ (FractionRing (D.ntw.Ok i k)) (toOk D i k (f g j)) /
          algebraMap _ (FractionRing (D.ntw.Ok i k)) (toOk D i k d))) ∧
      (Submodule.Quotient.mk z : ReciprocityTheory.Gal.H1 _) ∈ Gen.bk (bk0 D) i s k ψ v := by
  have hd' : toOk D i k d ≠ 0 := (map_ne_zero_iff _ (toOk_injective D i k)).2 hd
  have hd1 : algebraMap _ (FractionRing (D.ntw.Ok i k)) (toOk D i k d) ≠ 0 := by simpa using hd'
  have hd2 : (D.ntwbr i v hv).toLL d ≠ 0 := (map_ne_zero_iff _ (toLL_injective _)).2 hd
  refine ⟨⟨fun g j => Submodule.Quotient.mk
        (algebraMap _ (FractionRing (D.ntw.Ok i k)) (toOk D i k (f g j)) /
          algebraMap _ (FractionRing (D.ntw.Ok i k)) (toOk D i k d)), ?_, fun g h => ?_⟩,
    fun _ _ => rfl, ?_⟩
  · exact continuous_pi fun j => (continuous_div_mk (D.ntw.twistBaseCoefficientRing_isAdic i) (toOk D i k) hd hd').comp
      (continuous_of_crys _ _ hf j)
  · funext j
    rw [Pi.add_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, trep_apply D i s k ψ g (hψ g g.2)]
    beta_reduce
    rw [cocycle_of_crys _ _ hf g h j]
    simp only [← Submodule.mkQ_apply, map_add, map_sum, map_mul, add_div, Finset.sum_div, mul_div_assoc,
      ← LinearMap.map_smul, Algebra.smul_def]
  · refine mk_mem_bk D i s k ψ v hv (bk0 D) _ (((D.ntwbr i v hv).toLL d)⁻¹ •
      (fun g j => (D.ntwbr i v hv).toLL (f ((D.ntwbr i v hv).e.symm g) j)))
      (fun g j => algebraMap _ (FractionRing (D.ntw.Ok i k)) (toOk D i k (f g j)) /
          algebraMap _ (FractionRing (D.ntw.Ok i k)) (toOk D i k d))
      (Submodule.smul_mem _ _ hf) (fun g a => ⟨f g a, d, ⟨hd, ?_⟩, ?_⟩) (fun _ _ => rfl)
    · change (D.ntwbr i v hv).toLL d * (((D.ntwbr i v hv).toLL d)⁻¹ *
        (D.ntwbr i v hv).toLL (f ((D.ntwbr i v hv).e.symm ((D.ntwbr i v hv).e g)) a)) =
          (D.ntwbr i v hv).toLL (f g a)
      rw [MulEquiv.symm_apply_apply, mul_inv_cancel_left₀ hd2]
    · exact mul_div_cancel₀ _ hd1
end GlobalTheory.BKIntegralToRational
