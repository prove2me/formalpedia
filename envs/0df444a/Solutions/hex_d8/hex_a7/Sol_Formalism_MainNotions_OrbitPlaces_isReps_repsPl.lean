-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.isReps_repsPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:17:14.165276+00:00
-- url     : https://prove2.me/submissions/03808a6a-c6dd-41da-ac49-4ef355ef3229

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_ee.hex_38.Thm_Formalism_MainNotions_OrbitPlaces_bs_iter
import Theorems.hex_1c.hex_b3.Thm_Formalism_MainNotions_OrbitPlaces_bs_idem
import Theorems.hex_49.hex_7f.Thm_Formalism_MainNotions_OrbitPlaces_mem_reps
import Theorems.hex_eb.hex_ac.Thm_Formalism_MainNotions_OrbitPlaces_posPl_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (X : Inst D L) (p : ℕ) : IsReps D p (repsPl X p) := by
  rintro ⟨β, t⟩
  by_cases hs : IsSg D p
  · have hst : stepP D p = 2 • hP D p := if_pos hs
    have hR : ∀ r : Pl D, r ∈ repsPl X p ↔ r.1 = false ∧ X.bs (2 • hP D p) r.2 = r.2 := by
      intro r
      unfold repsPl
      rw [if_pos hs, Finset.mem_image]
      constructor
      · rintro ⟨s, hs', rfl⟩; exact ⟨rfl, by rw [← hst]; exact mem_reps.1 hs'⟩
      · rintro ⟨h1, h2⟩; exact ⟨r.2, mem_reps.2 (by rw [hst]; exact h2), Prod.ext h1.symm rfl⟩
    cases β with
    | false =>
      obtain ⟨i, hi⟩ := X.bs_orb (2 • hP D p) t
      refine ⟨(false, X.bs (2 • hP D p) t), ⟨(hR _).2 ⟨rfl, bs_idem X _ t⟩, 2 * i, ?_⟩, ?_⟩
      · rw [posPl_eq]
        have : ¬ (IsSg D p ∧ Odd (2 * i)) := fun h => (Nat.not_odd_iff_even.2 (even_two_mul i)) h.2
        rw [decide_eq_false this, mul_comm, mul_smul, hi]; rfl
      · rintro ⟨b, t1⟩ ⟨hr, e, he⟩
        obtain ⟨h1, h2⟩ := (hR _).1 hr
        simp only at h1 h2
        subst h1
        rw [posPl_eq] at he
        have he1 := congrArg Prod.fst he
        have he2 : t1 + e • hP D p = t := congrArg Prod.snd he
        have hev : Even e := by
          by_contra hne
          have : IsSg D p ∧ Odd e := ⟨hs, Nat.not_even_iff_odd.1 hne⟩
          simp [this] at he1
        obtain ⟨c, rfl⟩ := hev
        have : t = t1 + c • (2 • hP D p) := by rw [← he2, ← mul_smul, mul_two]
        rw [this, bs_iter, h2]
    | true =>
      obtain ⟨i, hi⟩ := X.bs_orb (2 • hP D p) (t - hP D p)
      refine ⟨(false, X.bs (2 • hP D p) (t - hP D p)), ⟨(hR _).2 ⟨rfl, bs_idem X _ _⟩, 2 * i + 1, ?_⟩, ?_⟩
      · rw [posPl_eq]
        have : IsSg D p ∧ Odd (2 * i + 1) := ⟨hs, odd_two_mul_add_one i⟩
        rw [decide_eq_true this, add_smul, one_smul, ← add_assoc, mul_comm, mul_smul, hi]; simp
      · rintro ⟨b, t1⟩ ⟨hr, e, he⟩
        obtain ⟨h1, h2⟩ := (hR _).1 hr
        simp only at h1 h2
        subst h1
        rw [posPl_eq] at he
        have he1 := congrArg Prod.fst he
        have he2 : t1 + e • hP D p = t := congrArg Prod.snd he
        have hod : Odd e := by
          by_contra hne
          have : ¬ (IsSg D p ∧ Odd e) := fun h => hne h.2
          simp [this] at he1
        obtain ⟨c, rfl⟩ := hod
        have : t - hP D p = t1 + c • (2 • hP D p) := by
          rw [← he2, add_smul, one_smul, ← mul_smul, mul_comm c 2]; abel
        rw [this, bs_iter, h2]
  · have hst : stepP D p = hP D p := if_neg hs
    have hR : ∀ r : Pl D, r ∈ repsPl X p ↔ X.bs (hP D p) r.2 = r.2 := by
      intro r
      unfold repsPl
      rw [if_neg hs, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro (⟨s, hs', rfl⟩ | ⟨s, hs', rfl⟩) <;> (rw [← hst]; exact mem_reps.1 hs')
      · intro h2
        have hm : r.2 ∈ reps X p := mem_reps.2 (by rw [hst]; exact h2)
        cases hb : r.1 with
        | false => exact Or.inl ⟨r.2, hm, Prod.ext hb.symm rfl⟩
        | true => exact Or.inr ⟨r.2, hm, Prod.ext hb.symm rfl⟩
    have hdec : ∀ e : ℕ, decide (IsSg D p ∧ Odd e) = false := fun e => decide_eq_false fun h => hs h.1
    obtain ⟨i, hi⟩ := X.bs_orb (hP D p) t
    refine ⟨(β, X.bs (hP D p) t), ⟨(hR _).2 (bs_idem X _ t), i, ?_⟩, ?_⟩
    · rw [posPl_eq, hdec, hi]; simp
    · rintro ⟨b, t1⟩ ⟨hr, e, he⟩
      have h2 := (hR _).1 hr
      simp only at h2
      rw [posPl_eq, hdec] at he
      have he1 : xor b false = β := congrArg Prod.fst he
      have he2 : t1 + e • hP D p = t := congrArg Prod.snd he
      rw [Bool.xor_false] at he1
      rw [← he2, bs_iter, h2, he1]
end Formalism.MainNotions.OrbitPlaces
