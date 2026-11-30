-- Prove2me | solution 1 for GlobalTheory.LvT.KerLat.frame_ker_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:12:09.012168+00:00
-- url     : https://prove2.me/submissions/53ca000d-56ea-4c81-b76b-6078b8506e6a

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Theorems.hex_f9.hex_28.Thm_GlobalTheory_LvT_KerLat_mem_std
import Theorems.hex_38.hex_76.Thm_GlobalTheory_LvT_KerLat_single_std
import Theorems.hex_18.hex_4e.Thm_GlobalTheory_LvT_KerLat_exists_frame_adapted
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
open Formalism.BasicNotions
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.KerLat
theorem _root_.solution (hn : 0 < n) (p : LocF.PP Lc n) (h : GL (Fin n) Lc.K)
    (hh : ∀ x, (h : Matrix (Fin n) (Fin n) Lc.K).mulVec x ∈ p.ker ↔ x ∈ Lc.std n) :
    ∃ (h₁ : GL (Fin n) Lc.K) (k : GL (Fin n) Lc.O), Lc.IsFrame n h₁ p.1.L ∧
      h = h₁ * (dq Lc.K hn (Units.mk0 _ Lc.q_ne) * Matrix.GeneralLinearGroup.map Lc.O.subtype k) := by
  obtain ⟨h₁, c, hc, hf, hx⟩ := exists_frame_adapted hn p
  set d := dq Lc.K hn (Units.mk0 _ Lc.q_ne) with hd
  have hdx : ∀ (x : Fin n → Lc.K) a, (d : Matrix (Fin n) (Fin n) Lc.K).mulVec x a =
      if a = ⟨0, hn⟩ then (q : Lc.K) * x a else x a := by
    intro x a
    show (Matrix.diagonal _).mulVec x a = _
    rw [Matrix.mulVec_diagonal]
    split_ifs with ha
    · subst ha; simp
    · simp [Function.update_of_ne ha]
  have h2 : ∀ x, ((h₁ * d : GL (Fin n) Lc.K) : Matrix (Fin n) (Fin n) Lc.K).mulVec x ∈ p.ker ↔ x ∈ Lc.std n := by
    intro x
    rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    constructor
    · rintro ⟨h3, h4⟩
      have hs := (mem_std _).1 ((hf _).1 h3)
      have h5 := (hx fun a => ⟨_, hs a⟩).symm.trans h4
      obtain ⟨y, hy⟩ := (Lc.res_ker _).1 ((mul_eq_zero.1 h5).resolve_right hc)
      rw [mem_std]
      intro a
      by_cases ha : a = ⟨0, hn⟩
      · subst ha
        simp only [hdx, if_true] at hy
        rw [mul_left_cancel₀ Lc.q_ne hy]
        exact y.2
      · have := hs a
        rwa [hdx, if_neg ha] at this
    · intro h3
      rw [mem_std] at h3
      have hs : ∀ a, (d : Matrix (Fin n) (Fin n) Lc.K).mulVec x a ∈ Lc.O := by
        intro a
        rw [hdx]
        split_ifs
        · exact mul_mem (natCast_mem _ _) (h3 a)
        · exact h3 a
      refine ⟨(hf _).2 ((mem_std _).2 hs), (hx fun a => ⟨_, hs a⟩).trans ?_⟩
      rw [(Lc.res_ker _).2 ⟨⟨_, h3 ⟨0, hn⟩⟩, by simp [hdx]⟩, zero_mul]
  have key : ∀ g g' : GL (Fin n) Lc.K,
      (∀ x, (g : Matrix (Fin n) (Fin n) Lc.K).mulVec x ∈ p.ker ↔ x ∈ Lc.std n) →
      (∀ x, (g' : Matrix (Fin n) (Fin n) Lc.K).mulVec x ∈ p.ker ↔ x ∈ Lc.std n) →
      ∀ a b, ((g⁻¹ * g' : GL (Fin n) Lc.K) : Matrix (Fin n) (Fin n) Lc.K) a b ∈ Lc.O := by
    intro g g' hg hg' a b
    have h3 := (hg' _).2 (single_std b)
    have h4 : ((g⁻¹ * g' : GL (Fin n) Lc.K) : Matrix (Fin n) (Fin n) Lc.K).mulVec (Pi.single b 1) ∈ Lc.std n := by
      rw [← hg, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_left]
      exact h3
    have := (mem_std _).1 h4 a
    simpa using this
  have k1 := key _ _ h2 hh
  have k2 := key _ _ hh h2
  have inj : Function.Injective fun A : Matrix (Fin n) (Fin n) Lc.O => A.map Lc.O.subtype :=
    Matrix.map_injective Subtype.val_injective
  let A : Matrix (Fin n) (Fin n) Lc.O := Matrix.of fun a b => ⟨_, k1 a b⟩
  let B : Matrix (Fin n) (Fin n) Lc.O := Matrix.of fun a b => ⟨_, k2 a b⟩
  have eA : A.map Lc.O.subtype = (((h₁ * d)⁻¹ * h : GL (Fin n) Lc.K) : Matrix (Fin n) (Fin n) Lc.K) := rfl
  have eB : B.map Lc.O.subtype = ((h⁻¹ * (h₁ * d) : GL (Fin n) Lc.K) : Matrix (Fin n) (Fin n) Lc.K) := rfl
  refine ⟨h₁, ⟨A, B, inj ?_, inj ?_⟩, hf, ?_⟩
  · simp only
    rw [Matrix.map_mul, eA, eB, ← Units.val_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_assoc,
      mul_inv_cancel_left, inv_mul_cancel, Units.val_one]
  · simp only
    rw [Matrix.map_mul, eA, eB, ← Units.val_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_assoc,
      mul_inv_cancel_left, inv_mul_cancel, Units.val_one]
  · rw [← mul_assoc, ← inv_mul_eq_iff_eq_mul]
    apply Units.ext
    exact eA.symm
end GlobalTheory.LvT.KerLat
