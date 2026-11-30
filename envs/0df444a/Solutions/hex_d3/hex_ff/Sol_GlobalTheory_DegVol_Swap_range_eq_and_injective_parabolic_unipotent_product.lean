-- Prove2me | solution 1 for GlobalTheory.DegVol.Swap.range_eq_and_injective_parabolic_unipotent_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:11:15.047227+00:00
-- url     : https://prove2.me/submissions/4f21377a-16a4-420c-a983-618dee48baf4

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_33.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UEmbMulPEl
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Theorems.hex_59.hex_ca.Thm_GlobalTheory_DegVol_Swap_res_ext
import Theorems.hex_ac.hex_c4.Thm_GlobalTheory_DegVol_Swap_mp_ext
import Theorems.hex_47.hex_08.Thm_GlobalTheory_DegVol_Swap_pTop_eq
import Theorems.hex_55.hex_68.Thm_GlobalTheory_DegVol_Swap_uEmb_mul_pTop
import Theorems.hex_4e.hex_61.Thm_GlobalTheory_DegVol_Swap_surj_topAct
import Theorems.hex_20.hex_f6.Thm_GlobalTheory_DegVol_Swap_mp_topAct
import Theorems.hex_68.hex_9d.Thm_GlobalTheory_DegVol_Swap_upperIn_zero
import Theorems.hex_f6.hex_e9.Thm_GlobalTheory_DegVol_Swap_cont_topAct
import Theorems.hex_d8.hex_73.Thm_GlobalTheory_DegVol_Swap_cont_pTop
import Theorems.hex_38.hex_09.Thm_GlobalTheory_DegVol_Swap_pTop_inj
import Theorems.hex_d9.hex_dd.Thm_GlobalTheory_DegVol_Swap_pOf_mul_ee
import Theorems.hex_47.hex_1d.Thm_GlobalTheory_DegVol_Swap_upper_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8f.hex_5c.Thm_GlobalTheory_Amp_Swap_cont_pOf
import Theorems.hex_7e.hex_8c.Thm_GlobalTheory_Amp_Swap_cont_uEmb
import Theorems.hex_ac.hex_46.Thm_GlobalTheory_Amp_Swap_nil_upper
import Theorems.hex_09.hex_08.Thm_GlobalTheory_Amp_UEmb_det_upper
import Theorems.hex_7d.hex_6e.Thm_GlobalTheory_Amp_UEmb_uEmb_mul
import Theorems.hex_73.hex_1e.Thm_GlobalTheory_Amp_UEmb_uEmb_one
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.Swap
open GlobalTheory.Amp.Swap
variable {k r j : ℕ}
namespace GlobalTheory.DegVol.Swap
theorem _root_.solution : ∀ (k r j : ℕ) (β : Fin r → ℕ), Monotone β → (∀ a b : Fin r, j ≤ b.val → (β a = β b ↔ j ≤ a.val)) → lebR0 k r j β = (volume : Measure ((UTin β → ℂ) × PTop k r j)).map (fun q => Matrix.of.symm (pTop k r j q.2 * uEmb k r (upperIn β q.1))) ∧ Set.range (rEl k r j β) = Set.range (fun q : (UTin β → ℂ) × PTop k r j => pTop k r j q.2 * uEmb k r (upperIn β q.1)) ∧ Function.Injective (fun q : (UTin β → ℂ) × PTop k r j => pTop k r j q.2 * uEmb k r (upperIn β q.1)) ∧ (j = 0 → lebR0 k r j β = lebN k r) := by
  intro k r j β _ hβ
  have hz := upperIn_zero β hβ
  have hn : ∀ x : UTin β → ℂ, IsNilpotent (upperIn β x - 1) := fun x => nil_upper _
  have hd : ∀ x : UTin β → ℂ, IsUnit (upperIn β x).det := fun x => by simp [upperIn, UEmb.det_upper]
  have hr : ∀ q : (UTin β → ℂ) × PTop k r j,
      rEl k r j β q = pTop k r j (topAct (upperIn β q.1) q.2) * uEmb k r (upperIn β q.1) :=
    fun q => uEmb_mul_pTop _ (hz q.1) (hd q.1) q.2
  haveI s1 : SFinite (volume : Measure (STop r j)) := Measure.prod.instSFinite
  haveI s2 : SFinite (volume : Measure (PTop k r j)) := Measure.prod.instSFinite
  haveI b1 : BorelSpace (STop r j) := Prod.borelSpace
  haveI b2 : BorelSpace (PTop k r j) := Prod.borelSpace
  haveI b3 : BorelSpace ((UTin β → ℂ) × PTop k r j) := Prod.borelSpace
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hΦ : MeasurePreserving (fun q : (UTin β → ℂ) × PTop k r j => (q.1, topAct (upperIn β q.1) q.2)) volume volume :=
      (MeasurePreserving.id (volume : Measure (UTin β → ℂ))).skew_product
        (g := fun x q => topAct (k := k) (j := j) (upperIn β x) q)
        (cont_topAct β).measurable (Filter.Eventually.of_forall fun x => (mp_topAct _ (hz x) (hn x)).map_eq)
    have hG : Continuous fun q : (UTin β → ℂ) × PTop k r j =>
        (Matrix.of.symm (pTop k r j q.2 * uEmb k r (upperIn β q.1)) : Mt k r) :=
      (cont_pTop.comp continuous_snd).matrix_mul ((cont_uEmb k r).comp
        ((extZ (fun p : UT r => β p.1.1 = β p.1.2) ℂ).continuous_of_finiteDimensional.comp continuous_fst))
    conv_rhs => rw [← hΦ.map_eq]
    rw [Measure.map_map hG.measurable hΦ.measurable, lebR0]
    congr 1
    funext q
    simp only [Function.comp]
    rw [hr]
  · ext m
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(q.1, topAct (upperIn β q.1) q.2), (hr q).symm⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨p, hp⟩ := surj_topAct (k := k) _ (hz q.1) (hn q.1) q.2
      exact ⟨(q.1, p), by rw [hr]; simp only [hp]⟩
  · intro q q' h
    simp only at h
    have h1 : upperIn β q.1 = upperIn β q'.1 := by
      ext a b
      have := congrFun (congrFun h (eI k r a)) (eI k r b)
      rwa [pTop_eq, pTop_eq, pOf_mul_ee, pOf_mul_ee] at this
    have h2 : q.1 = q'.1 := Function.LeftInverse.injective (res_ext _ _) (upper_inj h1)
    refine Prod.ext h2 (pTop_inj ?_)
    have h3 : uEmb k r (upperIn β q.1) * uEmb k r (upperIn β q.1)⁻¹ = 1 := by
      rw [← UEmb.uEmb_mul, Matrix.mul_nonsing_inv _ (hd _), UEmb.uEmb_one]
    have := congrArg (· * uEmb k r (upperIn β q.1)⁻¹) h
    simpa only [← h1, Matrix.mul_assoc, h3, Matrix.mul_one] using this
  · rintro rfl
    haveI s3 : SFinite (volume : Measure ((UT r → ℂ) × (Fin r → ℝ))) := Measure.prod.instSFinite
    haveI s4 : SFinite (volume : Measure (PPar k r)) := Measure.prod.instSFinite
    have hΦ : MeasurePreserving (fun q : (UTin β → ℂ) × PTop k r 0 =>
        ((extZ (fun p : UT r => β p.1.1 = β p.1.2) ℂ q.1, (extR k r 0 q.2.1, extS r 0 q.2.2)) : (UT r → ℂ) × PPar k r))
        volume volume :=
      (mp_ext (fun p : UT r => β p.1.1 = β p.1.2) ℂ fun p => (hβ _ _ (Nat.zero_le _)).2 (Nat.zero_le _)).prod
        ((mp_ext (fun a : Fin r => 0 ≤ a.val) (Fin (k + 1) → ℂ) fun _ => Nat.zero_le _).prod
          ((mp_ext (fun p : UT r => 0 ≤ p.1.1.val) ℂ fun _ => Nat.zero_le _).prod
            (mp_ext (fun a : Fin r => 0 ≤ a.val) ℝ fun _ => Nat.zero_le _)))
    have hG : Continuous fun q : (UT r → ℂ) × PPar k r =>
        (Matrix.of.symm (uEmb k r (upper q.1) * pOf k r q.2) : Mt k r) :=
      ((cont_uEmb k r).comp continuous_fst).matrix_mul ((cont_pOf k r).comp continuous_snd)
    rw [lebN, ← hΦ.map_eq, Measure.map_map hG.measurable hΦ.measurable, lebR0]
    rfl
end GlobalTheory.DegVol.Swap
