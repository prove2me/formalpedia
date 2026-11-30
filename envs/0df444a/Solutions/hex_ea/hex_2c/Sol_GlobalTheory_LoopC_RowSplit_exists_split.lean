-- Prove2me | solution 1 for GlobalTheory.LoopC.RowSplit.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:11:01.904265+00:00
-- url     : https://prove2.me/submissions/d6c330ef-dda4-4028-b043-5e1fc55a830b

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice
import Theorems.hex_24.hex_17.Thm_GlobalTheory_LoopC_RowSplit_hsmul
import Theorems.hex_5b.hex_49.Thm_GlobalTheory_LoopC_RowSplit_mem_orth_span
import Theorems.hex_23.hex_7f.Thm_GlobalTheory_LoopC_RowSplit_mem_unimod
import Theorems.hex_1c.hex_b3.Thm_GlobalTheory_LoopC_RowSplit_mem_inv
import Theorems.hex_0c.hex_07.Thm_GlobalTheory_LoopC_RowSplit_StarStable_inv
import Theorems.hex_15.hex_a9.Thm_GlobalTheory_LoopC_RowSplit_smul_mem_idSpan
import Theorems.hex_38.hex_70.Thm_GlobalTheory_LoopC_RowSplit_IsHyp_fe
import Theorems.hex_9e.hex_2b.Thm_GlobalTheory_LoopC_RowSplit_exists_dual_frame
import Theorems.hex_4f.hex_cf.Thm_GlobalTheory_LoopC_RowSplit_prj_apply
import Theorems.hex_71.hex_51.Thm_GlobalTheory_LoopC_RowSplit_e_prj
import Theorems.hex_9c.hex_12.Thm_GlobalTheory_LoopC_RowSplit_f_prj
import Theorems.hex_26.hex_75.Thm_GlobalTheory_LoopC_RowSplit_chg_apply
import Theorems.hex_75.hex_0b.Thm_GlobalTheory_LoopC_RowSplit_chg_of_orth
import Theorems.hex_66.hex_ff.Thm_GlobalTheory_LoopC_RowSplit_exists_chg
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
namespace GlobalTheory.LoopC.RowSplit
theorem _root_.solution (hE : Formalism.HermitianLatticesTheory.IsCMUnram E) {e f : Fin r → S.V} (h : IsHyp e f) {z : S.V}
    (hez : ∀ a, S.hT (e a) z = 0) (hfz : ∀ a, S.hT (f a) z = 0)
    {B : Fin r → FI E} (h0 : ∀ a, B a ≠ 0) (hB : ∀ a, StarStable (B a))
    {Λ : Submodule (𝓞 E) S.V} (hl : Submodule.IsLattice E Λ) (hu : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hz : z ∈ Λ)
    (hX : Λ ⊓ toO S (Submodule.span E (Set.range e)) = idSpan (fun a => (B a)⁻¹) e)
    (hprim : ∀ (c : E), ∀ x ∈ Submodule.span E (Set.range e), x + c • z ∈ Λ → ∃ o : 𝓞 E, (o : E) = c) :
    ∃ n : S.V ≃ₗ[E] S.V, n ∈ Formalism.HermitianLatticesTheory.isom S.hT ∧ (∀ a, n (e a) = e a) ∧ n z = z ∧
      (∀ x ∈ orth S (Submodule.span E (Set.range e)), n x - x ∈ Submodule.span E (Set.range e)) ∧
      Formalism.HermitianLatticesTheory.gmap n Λ = idSpan (fun a => (B a)⁻¹) e ⊔
        (Formalism.HermitianLatticesTheory.gmap n Λ ⊓ toO S (orth S (Submodule.span E (Set.range e ∪ Set.range f)))) ⊔ idSpan B f := by
  obtain ⟨f', h', hf'z, hf'L⟩ := exists_dual_frame hE h hez hfz h0 hB hl hu hz hX hprim
  obtain ⟨n, hn, hnv⟩ := exists_chg h h'
  have hne : ∀ a, n (e a) = e a := by
    intro a
    have : prj e f' (e a) = 0 := by simp [prj_apply, h.1, h'.fe]
    rw [hnv, chg_of_orth h' (fun b => h.1 b a), this]
    simp
  have hnf : ∀ a, n (f' a) = f a := by
    intro a
    have : prj e f' (f' a) = 0 := by simp [prj_apply, h'.2.1, h'.2.2]
    rw [hnv, chg_apply, this]
    simp [h'.2.1, h'.2.2]
  have heL : ∀ a, ∀ x ∈ (B a)⁻¹, x • e a ∈ Λ := by
    intro a x hx
    have := smul_mem_idSpan (I := fun a => (B a)⁻¹) e hx
    rw [← hX] at this
    exact this.1
  refine ⟨n, hn, hne, ?_, fun x hx => ?_, le_antisymm ?_ (sup_le (sup_le ?_ inf_le_left) ?_)⟩
  · have : prj e f' z = z := by simp [prj_apply, hez, hf'z]
    rw [hnv, chg_of_orth h' hez, this]
    simp [hfz]
  · rw [hnv, chg_of_orth h' (fun a => mem_orth_span.1 hx _ ⟨a, rfl⟩), sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
  · rintro _ ⟨v, hv, rfl⟩
    have h1 : ∀ a, S.hT (f' a) v ∈ (B a)⁻¹ := by
      intro a
      rw [mem_inv (h0 a)]
      intro y hy
      have := (mem_unimod hu v).1 hv _ (hf'L a _ (hB a y hy))
      rwa [hsmul, star_star, mul_comm] at this
    have h2 : ∀ a, S.hT (e a) v ∈ B a := by
      intro a
      rw [← inv_inv (B a), mem_inv (inv_ne_zero (h0 a))]
      intro y hy
      have := (mem_unimod hu v).1 hv _ (heL a _ ((hB a).inv (h0 a) y hy))
      rwa [hsmul, star_star, mul_comm] at this
    have h3 : prj e f' v ∈ Λ := by
      rw [prj_apply]
      exact Λ.sub_mem (Λ.sub_mem hv (Λ.sum_mem fun a _ => heL a _ (h1 a)))
        (Λ.sum_mem fun a _ => hf'L a _ (h2 a))
    show n v ∈ _
    rw [hnv, chg_apply]
    refine Submodule.add_mem_sup (Submodule.add_mem_sup ?_ ⟨⟨_, h3, ?_⟩, ?_⟩) ?_
    · exact Submodule.sum_mem _ fun a _ => smul_mem_idSpan (I := fun a => (B a)⁻¹) e (h1 a)
    · show n _ = _
      rw [hnv, chg_apply]
      simp [e_prj h', f_prj h', prj_apply e f' (prj e f' v)]
    · refine mem_orth_span.2 ?_
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact e_prj h a _
      · exact f_prj h a _
    · exact Submodule.sum_mem _ fun a _ => smul_mem_idSpan f (h2 a)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, x, hx, rfl⟩
    refine ⟨_, heL a x hx, ?_⟩
    show n _ = _
    rw [map_smul, hne]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, x, hx, rfl⟩
    refine ⟨_, hf'L a x hx, ?_⟩
    show n _ = _
    rw [map_smul, hnf]
end GlobalTheory.LoopC.RowSplit
