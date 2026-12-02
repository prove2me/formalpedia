-- Prove2me | solution 1 for Formalism.MainNotions.G.PolBridge.combined_weight_of_nested_sets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:54:32.192157+00:00
-- url     : https://prove2.me/submissions/784c41b6-64bf-47a6-ae69-6a591e7b6136

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Theorems.hex_d2.hex_8e.Thm_Formalism_MainNotions_G_PolBridge_mem_ycond_iff
import Theorems.hex_73.hex_a3.Thm_Formalism_MainNotions_G_PolBridge_isoSub_eq_bot
import Theorems.hex_8d.hex_1f.Thm_Formalism_MainNotions_G_PolBridge_mem_iSup_iso_iff
import Theorems.hex_fa.hex_da.Thm_Formalism_MainNotions_G_PolBridge_ycond_top
import Theorems.hex_b9.hex_b1.Thm_Formalism_MainNotions_G_PolBridge_map_mem_Pol_iff
import Theorems.hex_eb.hex_83.Thm_Formalism_MainNotions_G_PolBridge_lowest_degree_le_iff_types
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6a.hex_26.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_charZero
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_e4.hex_b9.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_Psi_map
import Theorems.hex_db.hex_bb.Thm_Formalism_MainNotions_G_Joints_polIsoDecompB_of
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.PolBridge
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
open Classical
namespace Formalism.MainNotions.G.PolBridge
theorem _root_.solution (D : Formalism.BasicNotions.D7) (X : Formalism.MainNotions.flipOneThree.Inst) (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D)
    (h15 : Formalism.MainNotions.CovariantDegrees.SaturatedLowerSetSpan D) : Formalism.MainNotions.flipOneThree.adm8 D X := by
  intro N LL q J M hJ
  have hp := X.std.1.prime
  have hKz : CharZero (KK X.O) := dvr_fraction_field_charZero X.setting hp
  have hOz : CharZero X.O := (algebraMap X.O (KK X.O)).charZero
  have hinj : Function.Injective (algebraMap X.O (KK X.O)) := IsFractionRing.injective X.O (KK X.O)
  have hr : NeZero X.r := ⟨X.hm⟩
  set Lt : Letters (Fin N) := ⟨LL.vec⟩ with hLt
  let Ix : Set (Fin (N + 1)) := {i | ∃ k, J k = i.val}
  let pi : Fin (N + 1) → Set (Fin X.r → ℤ) := fun i =>
    {lam | Dominant lam ∧ ∀ k, J k = i.val → ((lam ⟨0, Nat.pos_of_ne_zero X.hm⟩ : ℤ) : WithTop ℤ) ≤ M k}
  have hpi : ∀ i, Formalism.MainNotions.CovariantDegrees.DomLowerSet (pi i) := by
    intro i
    refine ⟨fun mu h => h.1, fun mu hmu nu hnu hle => ⟨hnu, fun k hk => le_trans ?_ (hmu.2 k hk)⟩⟩
    have := hle.1 ⟨0, Nat.pos_of_ne_zero X.hm⟩
    have e1 : (Finset.univ.filter (· ≤ (⟨0, Nat.pos_of_ne_zero X.hm⟩ : Fin X.r))) = {⟨0, Nat.pos_of_ne_zero X.hm⟩} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; apply Fin.ext; have := Fin.le_def.1 h; change b.val ≤ 0 at this; show b.val = 0; omega
      · intro h; rw [h]
    rw [e1, Finset.sum_singleton, Finset.sum_singleton] at this
    exact_mod_cast this
  have hB := (h15 X.O N X.r Lt LL.deg pi hpi).1 Ix

  have hdec := fun (i : Fin (N + 1)) =>
    Formalism.MainNotions.G.Joints.polIsoDecompB_of D h2 (KK X.O) (Fin N) Lt X.r {l : Fin N | l.val < i.val}

  have hcond : ∀ (i : Fin (N + 1)) (G : MvPolynomial (Fin N × Fin X.r) (KK X.O)),
      G ∈ (⨆ lam ∈ pi i, isoSub (glOps (KK X.O) X.r Lt {l : Fin N | l.val < i.val}) lam) ↔
        ∀ k, J k = i.val → G ∈ YCond (KK X.O) (r := X.r) LL (J k) (M k) := by
    intro i G
    obtain ⟨e, he, hd⟩ := hdec i
    rw [mem_iSup_iso_iff Lt _ e he hd]
    constructor
    · intro h k hk
      cases hM : M k with
      | top => rw [ycond_top]; exact Submodule.mem_top
      | coe Mk =>
        rw [mem_ycond_iff D LL (J k) Mk G]
        have hS : {l : Fin N | (l : ℕ) < J k} = {l : Fin N | l.val < i.val} := by rw [hk]
        rw [hS, lowest_degree_le_iff_types D h2 Lt _ e he G Mk]
        intro mu hmu
        have := (h mu hmu).2 k hk
        rw [hM] at this
        exact_mod_cast this
    · intro h mu hmu
      refine ⟨?_, fun k hk => ?_⟩
      · by_contra hdom
        apply hmu
        obtain ⟨_, _, hmem⟩ := hd G
        have : e mu G ∈ isoSub (glOps (KK X.O) X.r Lt {l : Fin N | l.val < i.val}) mu := hmem mu
        rw [isoSub_eq_bot D h2 Lt _ mu hdom] at this
        exact (Submodule.mem_bot _).1 this
      · have hY := h k hk
        cases hM : M k with
        | top => exact le_top
        | coe Mk =>
          rw [hM, mem_ycond_iff D LL (J k) Mk G] at hY
          have hS : {l : Fin N | (l : ℕ) < J k} = {l : Fin N | l.val < i.val} := by rw [hk]
          rw [hS, lowest_degree_le_iff_types D h2 Lt _ e he G Mk] at hY
          exact_mod_cast hY mu hmu
  have hmemL : ∀ G : MvPolynomial (Fin N × Fin X.r) X.O,
      G ∈ Formalism.MainNotions.CovariantDegrees.nestLat X.O N X.r Lt LL.deg pi Ix ↔
        G ∈ Pol X.O X.r LL.deg ∧ ∀ k, MvPolynomial.map (algebraMap X.O (KK X.O)) G ∈ YCond (KK X.O) (r := X.r) LL (J k) (M k) := by
    intro G
    constructor
    · rintro ⟨hPol, hI⟩
      refine ⟨hPol, fun k => ?_⟩
      exact (hcond ⟨J k, Nat.lt_succ_of_le (hJ k)⟩ _).1 (hI _ ⟨k, rfl⟩) k rfl
    · rintro ⟨hPol, hY⟩
      refine ⟨hPol, fun i hi => ?_⟩
      rw [hcond]
      intro k _
      exact hY k
  have hY : ∀ F, F ∈ YjtZ X.O (r := X.r) LL J M ↔
      ∃ G ∈ Formalism.MainNotions.CovariantDegrees.nestLat X.O N X.r Lt LL.deg pi Ix, MvPolynomial.map (algebraMap X.O (KK X.O)) G = F := by
    intro F
    simp only [hmemL]
    constructor
    · rintro ⟨hF1, G, rfl⟩
      have hF1' : (MvPolynomial.map (algebraMap X.O (KK X.O)) G) ∈ Yjt (KK X.O) (r := X.r) LL J M := hF1
      rw [Yjt, Submodule.mem_inf, Submodule.mem_iInf] at hF1'
      exact ⟨G, ⟨(map_mem_Pol_iff _ hinj _ G).1 hF1'.1, hF1'.2⟩, rfl⟩
    · rintro ⟨G, ⟨hPol, hYk⟩, rfl⟩
      refine ⟨?_, G, rfl⟩
      show MvPolynomial.map (algebraMap X.O (KK X.O)) G ∈ Yjt (KK X.O) (r := X.r) LL J M
      rw [Yjt, Submodule.mem_inf, Submodule.mem_iInf]
      exact ⟨(map_mem_Pol_iff _ hinj _ G).2 hPol, hYk⟩

  have hgen : (MvPolynomial.map (algebraMap X.O (KK X.O))) ''
      {G | ∃ P : PPath X.r N Lt LL.deg, ∃ I, IsSt P.mu I ∧ (∀ i ∈ Ix, P.mu i ∈ pi i) ∧ G = Psi X.O P.mu I} =
      {F | ∃ (P : PPath X.r N Lt LL.deg) (I : ℤ → Finset (Fin X.r)),
        (∀ k, ((P.mu ⟨J k, Nat.lt_succ_of_le (hJ k)⟩ ⟨0, Nat.pos_of_ne_zero X.hm⟩ : ℤ) : WithTop ℤ) ≤ M k) ∧
          IsSt P.mu I ∧ F = Psi (KK X.O) P.mu I} := by
    ext F
    constructor
    · rintro ⟨G, ⟨P, I, hSt, hpiP, rfl⟩, rfl⟩
      refine ⟨P, I, fun k => (hpiP ⟨J k, Nat.lt_succ_of_le (hJ k)⟩ ⟨k, rfl⟩).2 k rfl, hSt, ?_⟩
      exact Formalism.MainNotions.G.Joints.StandardMonomialSpace.Psi_map _ P.mu I
    · rintro ⟨P, I, hk, hSt, rfl⟩
      refine ⟨Psi X.O P.mu I, ⟨P, I, hSt, fun i hi => ⟨P.dom i, fun k hki => ?_⟩, rfl⟩,
        Formalism.MainNotions.G.Joints.StandardMonomialSpace.Psi_map _ P.mu I⟩
      have : i = ⟨J k, Nat.lt_succ_of_le (hJ k)⟩ := Fin.ext hki.symm
      subst this
      exact hk k
  ext F
  rw [hY F]
  have hB' : ∀ G, G ∈ Formalism.MainNotions.CovariantDegrees.nestLat X.O N X.r Lt LL.deg pi Ix ↔
      G ∈ Formalism.MainNotions.CovariantDegrees.nestSpan X.O N X.r Lt LL.deg pi Ix := fun G => by rw [hB]; rfl
  simp only [hB']
  rw [← hgen]
  let φ : MvPolynomial (Fin N × Fin X.r) X.O →ₗ[X.O] MvPolynomial (Fin N × Fin X.r) (KK X.O) :=
    (MvPolynomial.mapAlgHom (Algebra.ofId X.O (KK X.O))).toLinearMap
  have hfun : (MvPolynomial.map (algebraMap X.O (KK X.O)) : MvPolynomial (Fin N × Fin X.r) X.O → _) = ⇑φ := rfl
  rw [hfun, ← Submodule.map_span, Submodule.mem_map]
  rfl
end Formalism.MainNotions.G.PolBridge
