-- Prove2me | solution 1 for MassDataMassesW.fundamental_domain_of_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:00:35.583317+00:00
-- url     : https://prove2.me/submissions/ebb8f1c1-bacb-430a-be7a-2a328b33be69

import Definitions.hex_1e.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnipotentFundamentalDomain
import Definitions.hex_b2.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NRatBridgeHolds
import Definitions.hex_e9.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_FundamentalDomainOfCompactOpen
import Theorems.hex_bf.hex_df.Thm_MassDataMassesW_kset_mul
import Theorems.hex_d4.hex_8b.Thm_MassDataMassesW_kset_inv
import Theorems.hex_ad.hex_46.Thm_MassDataMassesW_gf_eq_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_31.Thm_MassDataMassesW_NLev_core
import Theorems.hex_42.hex_46.Thm_MassDataMassesW_measurableSet_image_toInf
import Theorems.hex_76.hex_46.Thm_MassDataMassesW_split_toHA
import Theorems.hex_67.hex_93.Thm_MassDataMassesW_toInf_injective
import Theorems.hex_8d.hex_c0.Thm_MassDataMassesW_toInf_mul
import Theorems.hex_55.hex_90.Thm_MassDataMassesW_toInf_surjective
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
open MeasureTheory NumberField Set
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
open MassDataMassesW
namespace MassDataMassesW
theorem _root_.solution (hKo : KCompactOpen) (hRB : NRatBridge) : UnipotentFundamentalDomain := by
  intro hSA hNL hBK hS D X hb hK u FdN hTie hL hF
  have : BorelSpace (HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) := ⟨rfl⟩
  have : BorelSpace (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) := ⟨rfl⟩
  have : BorelSpace (HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) := ⟨rfl⟩

  have core : ∀ γ : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J,
      γ ∈ (HFinIn (AF X.B.I.F) X.B.I.cm.sig X.B.I.J : Subgroup (HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J)) →
      γ ∈ Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u) →
      ∀ (n : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) (s s' : X.B.I.Ginf), s ∈ FdN → s' ∈ FdN →
      (splitA X.B.I.cm.sig X.B.I.J n).1 = X.toInf hb s → (splitA X.B.I.cm.sig X.B.I.J n).2 ∈ KX X →
      (splitA X.B.I.cm.sig X.B.I.J (γ * n)).1 = X.toInf hb s' →
      (splitA X.B.I.cm.sig X.B.I.J (γ * n)).2 ∈ KX X → γ = 1 := by
    intro γ hγF hγN n s s' hs hs' h1 h2 h1' h2'
    set δ := (toHA X.B.I hb).symm γ with hδdef
    have hδ : toHA X.B.I hb δ = γ := (toHA X.B.I hb).apply_symm_apply γ
    obtain ⟨hGF, hinf, hfin⟩ := (hRB X hb u δ).1 ⟨by rw [hδ]; exact hγF, by rw [hδ]; exact hγN⟩
    have hsp : splitA X.B.I.cm.sig X.B.I.J γ = (X.toInf hb δ.1, finHA X hb δ.2) := by
      rw [← hδ]
      exact split_toHA X hb hS δ
    have hmul : splitA X.B.I.cm.sig X.B.I.J (γ * n) =
        splitA X.B.I.cm.sig X.B.I.J γ * splitA X.B.I.cm.sig X.B.I.J n := map_mul _ _ _
    rw [hsp] at hmul
    have hfinK : finHA X hb δ.2 ∈ KX X := by
      have e2 : finHA X hb δ.2 = (splitA X.B.I.cm.sig X.B.I.J (γ * n)).2 *
          ((splitA X.B.I.cm.sig X.B.I.J n).2)⁻¹ := by
        rw [hmul]
        simp
      rw [e2]
      exact (KX X).mul_mem h2' ((KX X).inv_mem h2)
    have hKs : δ.2 ∈ X.B.I.Kset := (hBK X hb δ.2).2 hfinK
    have hK2 := hNL X u δ.2 hfin hKs
    have hNO : δ.1 ∈ Formalism.L2.SG.PoincareInHH.PoincareSetting.NOinf X u := ⟨δ, hGF, rfl, hinf, hfin, hK2⟩
    have hreal : X.toInf hb s' = X.toInf hb (δ.1 * s) := by
      rw [toInf_mul, ← h1', hmul, ← h1]
      rfl
    have hs'' : s' = δ.1 * s := toInf_injective X hb hS hreal
    have hδ1 : δ.1 = 1 := hF.2.2 s hs δ.1 hNO (hs'' ▸ hs')
    have hδ1' : δ = 1 := gf_eq_one X hb δ hGF hδ1
    rw [← hδ, hδ1', map_one]

  obtain ⟨e, he⟩ := hS X.B.I.cm.sig X.B.I.J
  have hc : Continuous (splitA X.B.I.cm.sig X.B.I.J) := by rw [← he]; exact e.continuous_toFun
  have hm : Measurable (splitA X.B.I.cm.sig X.B.I.J) :=
    (continuous_fst.comp hc).measurable.prodMk (continuous_snd.comp hc).measurable
  have hTm : MeasurableSet (X.toInf hb '' FdN) := measurableSet_image_toInf X hb hS hF.1
  have hKm : MeasurableSet (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) := (hKo X).2.measurableSet
  have hRm : MeasurableSet ((X.toInf hb '' FdN) ×ˢ (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))) :=
    hTm.prod hKm
  have hFd : FdA X hb u FdN = Subtype.val ⁻¹' (splitA X.B.I.cm.sig X.B.I.J ⁻¹'
      ((X.toInf hb '' FdN) ×ˢ (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)))) := by
    ext n
    simp only [FdA, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_image]
    constructor
    · rintro ⟨s, hs, h1, h2⟩
      exact ⟨⟨s, hs, h1.symm⟩, h2⟩
    · rintro ⟨⟨s, hs, h1⟩, h2⟩
      exact ⟨s, hs, h1.symm, h2⟩
  have hmeas : MeasurableSet (FdA X hb u FdN) := by
    rw [hFd]
    exact measurable_subtype_coe (hm hRm)

  have cover : ∀ n : ↥(Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)),
      ∃ g : ratOf (K := Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)), g • n ∈ FdA X hb u FdN := by
    intro n
    obtain ⟨γ, hγF, hγN, hγK⟩ := hSA X u n n.2
    obtain ⟨t, ht⟩ := toInf_surjective X hb hS (splitA X.B.I.cm.sig X.B.I.J (γ * n)).1
    obtain ⟨s, hsNO, hst⟩ := hF.2.1 t
    obtain ⟨δ, hGF, hδs, hinf, hfin, hK2⟩ := hsNO
    obtain ⟨hγ'F, hγ'N⟩ := (hRB X hb u δ).2 ⟨hGF, hinf, hfin⟩
    have hKs : δ.2 ∈ X.B.I.Kset := by
      have hx := X.xu_K u
      have h2 := hL.2.1 _ hK2
      have : δ.2 = X.xu u * ((X.xu u)⁻¹ * δ.2 * X.xu u) * (X.xu u)⁻¹ := by group
      rw [this]
      exact kset_mul X (kset_mul X hx h2) (kset_inv X hx)
    have hfinK : finHA X hb δ.2 ∈ KX X := (hBK X hb δ.2).1 hKs
    refine ⟨⟨⟨toHA X.B.I hb δ * γ, (Nsub _ _ _ _).mul_mem hγ'N hγN⟩,
      Subgroup.mem_comap.2 (Subgroup.mul_mem _ hγ'F hγF)⟩, ?_⟩
    have hsp : splitA X.B.I.cm.sig X.B.I.J (toHA X.B.I hb δ * γ * (n : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J)) =
        (X.toInf hb δ.1, finHA X hb δ.2) * splitA X.B.I.cm.sig X.B.I.J (γ * n) := by
      rw [mul_assoc, map_mul, split_toHA X hb hS δ]
    refine ⟨s * t, hst, ?_, ?_⟩
    · show (splitA X.B.I.cm.sig X.B.I.J (toHA X.B.I hb δ * γ * (n : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J))).1 = _
      rw [hsp, toInf_mul, Prod.fst_mul, ← ht, hδs]
    · show (splitA X.B.I.cm.sig X.B.I.J (toHA X.B.I hb δ * γ * (n : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J))).2 ∈ _
      rw [hsp, Prod.snd_mul]
      exact (KX X).mul_mem hfinK hγK
  refine IsFundamentalDomain.mk' hmeas.nullMeasurableSet fun n => ?_
  obtain ⟨g0, hg0⟩ := cover n
  refine ⟨g0, hg0, fun g hg => ?_⟩

  obtain ⟨s, hs, h1, h2⟩ := hg0
  obtain ⟨s', hs', h1', h2'⟩ := hg
  have hγF : (((g * g0⁻¹ : ratOf (K := Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) :
      ↥(Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) ∈
      (HFinIn (AF X.B.I.F) X.B.I.cm.sig X.B.I.J : Subgroup (HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J)) :=
    Subgroup.mem_comap.1 (g * g0⁻¹).2
  have hγN := ((g * g0⁻¹ : ratOf (K := Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) :
      ↥(Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))).2
  have hgn0 : ((g * g0⁻¹ : ratOf (K := Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) :
      ↥(Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) * (g0 • n) = g • n := by
    rw [Subgroup.smul_def, Subgroup.smul_def, smul_eq_mul, smul_eq_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_assoc, inv_mul_cancel_left]
  have hgn : (((g * g0⁻¹ : ratOf (K := Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) :
      ↥(Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) *
      ((g0 • n : ↥(Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) =
      ((g • n : ↥(Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) : HA (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) :=
    congrArg Subtype.val hgn0
  have h1g : (g * g0⁻¹ : ratOf (K := Nsub (AF X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u))) = 1 := by
    have := core _ hγF hγN _ s s' hs hs' h1 h2 (by rw [hgn]; exact h1') (by rw [hgn]; exact h2')
    exact Subtype.ext (Subtype.ext this)
  exact mul_inv_eq_one.1 h1g
end MassDataMassesW
