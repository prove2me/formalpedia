-- Prove2me | solution 1 for P2M_GlobalTheory_Proof_exists_semisimplification__partial_step_204b8730740f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:59:35.809167+00:00
-- url     : https://prove2.me/submissions/c5c50008-4b3b-415b-bae3-fc70c3e2f7d5

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Theorems.hex_8c.hex_29.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__glue_apply_caeab1e7f1d8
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


section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
namespace GlobalTheory.Proof.exists_semisimplification'
variable {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V]
private theorem stable_sup' (f : Representation k Γ V) (A B : Submodule k V) (hA : Stable f A)
    (hB : Stable f B) : Stable f (A ⊔ B) := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (hA g a ha) (hB g b hb)
end GlobalTheory.Proof.exists_semisimplification'
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.exists_semisimplification'
variable {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V]
namespace GlobalTheory.Proof.exists_semisimplification'
theorem _root_.solution (ρ : Representation k Γ V) (U U' : Submodule k V) (hU : Stable ρ U)
    (hU' : Stable ρ U') (hle : U' ≤ U)
    (hmax : ∀ X, Stable ρ X → U' ≤ X → X ≤ U → X = U' ∨ X = U) (h : Partial ρ U') : Partial ρ U := by
  obtain ⟨s, m, Ws, hsU', hcomp, hWst, hind, hsup, htri⟩ := h
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U'
  obtain ⟨p, hp, hpU⟩ : ∃ p : V →ₗ[k] V, (∀ v, p v ∈ U') ∧ ∀ u ∈ U', p u = u :=
    ⟨U'.projection C hC, fun v => Submodule.projection_apply_mem hC v,
      fun u hu => Submodule.projection_apply_left hC ⟨u, hu⟩⟩
  have hpp : ∀ v, p (p v) = p v := fun v => hpU _ (hp v)
  set s' := glue ρ s U' p hp hpU hU' hsU' with hs'
  have hA : ∀ g, ∀ u ∈ U', s' g u = s g u := by
    intro g u hu
    rw [hs', glue_apply, hpU u hu, sub_self, map_zero, map_zero, sub_zero, add_zero]
  have hB : ∀ g w, p w = 0 → s' g w = ρ g w - p (ρ g w) := by
    intro g w hw
    rw [hs', glue_apply, hw, map_zero, sub_zero, zero_add]
  have hD : ∀ g v, s' g (v - p v) = s' g v - p (s' g v) := by
    intro g v
    have e1 : p (v - p v) = 0 := by rw [map_sub, hpp, sub_self]
    have e2 : p (s g (p v)) = s g (p v) := hpU _ (hsU' g _ (hp v))
    have e3 : s' g v = s g (p v) + (ρ g (v - p v) - p (ρ g (v - p v))) := by rw [hs', glue_apply]
    rw [hB g _ e1, e3, map_add, e2]
    generalize ρ g (v - p v) = x
    rw [map_sub, hpp, sub_self, add_zero, add_sub_cancel_left]
  set Wm : Submodule k V := U ⊓ LinearMap.ker p with hWm
  have hUle : ∀ v, p v ∈ U := fun v => hle (hp v)
  have hWmst : Stable s' Wm := by
    intro g w hw
    have hwk : p w = 0 := hw.2
    rw [hB g w hwk]
    refine ⟨sub_mem (hU g w hw.1) (hUle _), ?_⟩
    show p (ρ g w - p (ρ g w)) = 0
    rw [map_sub, hpp, sub_self]
  have hdisj : Disjoint U' Wm := by
    rw [Submodule.disjoint_def]
    intro x hx hxW
    have h0 : p x = 0 := hxW.2
    rw [← hpU x hx, h0]
  have hsupU : U' ⊔ Wm = U := by
    refine le_antisymm (sup_le hle inf_le_left) ?_
    intro u hu
    refine Submodule.mem_sup.mpr ⟨p u, hp u, u - p u, ⟨sub_mem hu (hUle u), ?_⟩, add_sub_cancel _ _⟩
    show p (u - p u) = 0
    rw [map_sub, hpp, sub_self]
  have hs'U' : Stable s' U' := by
    intro g u hu
    rw [hA g u hu]
    exact hsU' g u hu
  have hs'U : Stable s' U := hsupU ▸ stable_sup' s' U' Wm hs'U' hWmst
  have hirr : ∀ X ≤ Wm, Stable s' X → X = ⊥ ∨ X = Wm := by
    intro X hX hXs
    have hρX : Stable ρ (U' ⊔ X) := by
      intro g x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      have hbk : p b = 0 := (hX hb).2
      have hρb : ρ g b = p (ρ g b) + s' g b := by rw [hB g b hbk]; abel
      rw [map_add, hρb, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (hU' g a ha) (hp _)) (hXs g b hb)
    rcases hmax (U' ⊔ X) hρX le_sup_left (sup_le hle (hX.trans inf_le_left)) with h1 | h1
    · left
      exact le_bot_iff.mp (hdisj (h1 ▸ le_sup_right) hX)
    · right
      refine le_antisymm hX ?_
      intro w hw
      have hwU : w ∈ U' ⊔ X := h1 ▸ hw.1
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hwU
      have haW : a ∈ Wm := by
        have := sub_mem hw (hX hb)
        rwa [add_sub_cancel_right] at this
      have ha0 : a = 0 := Submodule.disjoint_def.mp hdisj a ha haW
      rw [ha0, zero_add]
      exact hb
  have hWsle : ∀ j < m, Ws j ≤ U' := fun j hj => hsup ▸ Finset.le_sup (Finset.mem_range.mpr hj)
  have hsuple : ∀ t ⊆ Finset.range m, t.sup Ws ≤ U' :=
    fun t ht => Finset.sup_le fun j hj => hWsle j (Finset.mem_range.mp (ht hj))
  unfold Partial
  refine ⟨s', m + 1, fun j => if j < m then Ws j else Wm, hs'U, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hWU hW
    set X : Submodule k V := W.map (LinearMap.id - p) with hX
    have hXmem : ∀ w ∈ W, w - p w ∈ X := fun w hw => ⟨w, hw, rfl⟩
    have hXWm : X ≤ Wm := by
      rintro x ⟨w, hw, rfl⟩
      refine ⟨sub_mem (hWU hw) (hUle w), ?_⟩
      show p (w - p w) = 0
      rw [map_sub, hpp, sub_self]
    have hXs : Stable s' X := by
      rintro g x ⟨w, hw, rfl⟩
      show s' g (w - p w) ∈ X
      rw [hD]
      exact hXmem _ (hW g w hw)
    rcases hirr X hXWm hXs with h0 | h0
    · have hWU' : W ≤ U' := by
        intro w hw
        have h1 : w - p w ∈ X := hXmem w hw
        rw [h0, Submodule.mem_bot, sub_eq_zero] at h1
        rw [h1]
        exact hp w
      have hWs : Stable s W := by
        intro g w hw
        rw [← hA g w (hWU' hw)]
        exact hW g w hw
      obtain ⟨W'', hW''s, hdis, hsup'⟩ := hcomp W hWU' hWs
      have hW''le : W'' ≤ U' := hsup' ▸ le_sup_right
      have hW''s' : Stable s' W'' := by
        intro g x hx
        rw [hA g x (hW''le hx)]
        exact hW''s g x hx
      refine ⟨W'' ⊔ Wm, stable_sup' s' W'' Wm hW''s' hWmst, ?_, ?_⟩
      · exact hdis.disjoint_sup_right_of_disjoint_sup_left (hsup' ▸ hdisj)
      · rw [← sup_assoc, hsup', hsupU]
    · have hYs : Stable s (W ⊓ U') := by
        intro g y hy
        refine ⟨?_, hsU' g y hy.2⟩
        rw [← hA g y hy.2]
        exact hW g y hy.1
      obtain ⟨C', hC's, hdis', hsup''⟩ := hcomp (W ⊓ U') inf_le_right hYs
      have hC'le : C' ≤ U' := hsup'' ▸ le_sup_right
      refine ⟨C', ?_, ?_, ?_⟩
      · intro g x hx
        rw [hA g x (hC'le hx)]
        exact hC's g x hx
      · rw [Submodule.disjoint_def]
        intro x hxW hxC
        exact Submodule.disjoint_def.mp hdis' x ⟨hxW, hC'le hxC⟩ hxC
      · refine le_antisymm (sup_le hWU (hC'le.trans hle)) ?_
        rw [← hsupU]
        refine sup_le (hsup'' ▸ sup_le_sup_right inf_le_left C') ?_
        rw [← h0]
        rintro x ⟨w, hw, rfl⟩
        show w - p w ∈ W ⊔ C'
        have hpw : p w ∈ W ⊔ C' := by
          have : p w ∈ W ⊓ U' ⊔ C' := hsup''.symm ▸ hp w
          exact sup_le_sup_right inf_le_left C' this
        exact sub_mem (Submodule.mem_sup_left hw) hpw
  · intro j hj
    by_cases hjm : j < m
    · simp only [if_pos hjm]
      intro g x hx
      rw [hA g x (hWsle j hjm hx)]
      exact hWst j hjm g x hx
    · simp only [if_neg hjm]
      exact hWmst
  · intro t ht i hi hit
    have hle' : t.sup (fun j => if j < m then Ws j else Wm) ≤ (t.erase m).sup Ws ⊔ Wm := by
      refine Finset.sup_le fun j hj => ?_
      by_cases hjm : j < m
      · simp only [if_pos hjm]
        exact le_sup_of_le_left (Finset.le_sup (Finset.mem_erase.mpr ⟨hjm.ne, hj⟩))
      · simp only [if_neg hjm]
        exact le_sup_right
    have hT0 : t.erase m ⊆ Finset.range m := by
      intro j hj
      obtain ⟨hjm, hjt⟩ := Finset.mem_erase.mp hj
      have := Finset.mem_range.mp (ht hjt)
      exact Finset.mem_range.mpr (by omega)
    by_cases him : i < m
    · simp only [if_pos him]
      have h1 : Disjoint (Ws i) ((t.erase m).sup Ws) :=
        hind hT0 (Finset.mem_range.mpr him) (fun h => hit (Finset.mem_of_mem_erase h))
      have h2 : Disjoint (Ws i ⊔ (t.erase m).sup Ws) Wm :=
        hdisj.mono_left (sup_le (hWsle i him) (hsuple _ hT0))
      exact (h1.disjoint_sup_right_of_disjoint_sup_left h2).mono_right hle'
    · simp only [if_neg him]
      have him' : i = m := by
        have := Finset.mem_range.mp hi
        omega
      subst him'
      refine hdisj.symm.mono_right (Finset.sup_le fun j hj => ?_)
      have hjm : j < i := by
        have h1 := Finset.mem_range.mp (ht hj)
        have h2 : j ≠ i := fun h => hit (h ▸ hj)
        omega
      simp only [if_pos hjm]
      exact hWsle j hjm
  · rw [Finset.range_add_one, Finset.sup_insert, if_neg (lt_irrefl m),
      Finset.sup_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj)), hsup, sup_comm, hsupU]
  · intro j hj g v hv
    have hsame : (Finset.range j).sup (fun j => if j < m then Ws j else Wm) = (Finset.range j).sup Ws :=
      Finset.sup_congr rfl (fun i hi => if_pos (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.lt_succ_iff.mp hj)))
    rw [hsame]
    by_cases hjm : j < m
    · simp only [if_pos hjm] at hv
      rw [hA g v (hWsle j hjm hv)]
      exact htri j hjm g v hv
    · simp only [if_neg hjm] at hv
      have hjm' : j = m := by omega
      subst hjm'
      rw [hB g v hv.2, sub_sub_cancel, hsup]
      exact hp _
end GlobalTheory.Proof.exists_semisimplification'
