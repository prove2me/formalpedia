-- Prove2me | solution 1 for GlobalTheory.FlagBasis.Cong.k2cong_iff_flagCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:22:45.231767+00:00
-- url     : https://prove2.me/submissions/c2cccd76-abec-42a8-a117-15c29d4d578e

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCongruenceIffFlagConditions
import Theorems.hex_ea.hex_1a.Thm_GlobalTheory_FlagBasis_Cong_col_iff
import Theorems.hex_37.hex_36.Thm_GlobalTheory_FlagBasis_Cong_mem_mL_iff
import Theorems.hex_d1.hex_a9.Thm_GlobalTheory_FlagBasis_Cong_matIn_int
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.Cong
namespace GlobalTheory.FlagBasis.Cong
theorem _root_.solution (I : AutInst) (g : ℕ) {ρ k : ℕ} (e0 f0 : Fin ρ → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
    (ew : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) (hR : IsRefFrame I g e0 f0 z0 bw bwd ew) (hn : I.n = 2 * ρ + k + 1)
    (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (hβ : IsLiftFrame I g (flagVec e0 f0 z0 bw bwd) β)
    (x : I.Gf) (hx : (x : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) ∈ St β) :
    K2cong I g e0 z0 bw x ↔ FlagCond (ZMod' I g) ρ k ew (matIn I β x) := by
  obtain ⟨-, -, -, -, ⟨-, hew0, hew, -⟩, ⟨hbw, hbwd⟩, -, -⟩ := hR
  obtain ⟨hfr, hcol⟩ := hβ
  have hX : (I.fmat x - 1) * (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) =
      (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) * (matIn I β x - 1) := by
    unfold matIn
    rw [sub_mul, mul_sub, one_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have key := col_iff (S := IntAf I.F I.E) (g := (g : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) _ _ _ _ β.inv_mul hX β.mul_inv
    (matIn_int I β x hx) (mL I g) (mem_mL_iff I g β hfr)
  have he : ∀ (a : Fin ρ) (j : Fin I.n), j.val = a.val → ((1 : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) •
      fun l => (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) l j) - e0 a ∈ mL I g := by
    intro a j hj
    have := hcol j
    rw [hj, flagVec, dif_pos a.2] at this
    rw [one_smul]; exact this
  have hz : ∀ (j : Fin I.n), j.val = ρ + k → ((1 : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F) •
      fun l => (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) l j) - z0 ∈ mL I g := by
    intro j hj
    have := hcol j
    rw [hj, flagVec, dif_neg (by omega), dif_neg (by omega), if_pos rfl] at this
    rw [one_smul]; exact this
  have hb : ∀ (a : Fin k) (j : Fin I.n), j.val = ρ + a.val → (ew •
      fun l => (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) l j) - bw a ∈ mL I g := by
    intro a j hj
    have := hcol j
    have ha : j.val - ρ < k := by omega
    rw [flagVec, dif_neg (by omega), dif_pos ha] at this
    have e : (⟨j.val - ρ, ha⟩ : Fin k) = a := Fin.ext (by simp only; omega)
    rw [e] at this
    have h2 := Submodule.smul_mem _ (⟨ew, hew⟩ : IntAf I.F I.E) this
    have e2 : ew • bwd (Fin.rev a) = 0 := by rw [hbwd, smul_smul, hew0, zero_smul]
    rw [Subring.smul_def] at h2
    simp only at h2
    rwa [smul_sub, smul_add, ← hbw, e2, add_zero] at h2
  have sup : ∀ (T : Set (VA I)) (a s : VA I), s ∈ T → a - s ∈ mL I g →
      a ∈ Submodule.span (IntAf I.F I.E) T ⊔ mL I g := fun T a s hs h => by
    have := add_mem (Submodule.mem_sup_right (S := Submodule.span (IntAf I.F I.E) T) h)
      (Submodule.mem_sup_left (Submodule.subset_span hs))
    rwa [sub_add_cancel] at this
  have k1 : ∀ (a : Fin ρ) (j : Fin I.n), j.val = a.val →
      (InMod I g (e0 '' {b | b.1 < a.1}) ((I.fmat x - 1) *ᵥ e0 a) ↔
        ∀ i : Fin I.n, a.val ≤ i.val → ZMod' I g ((matIn I β x - 1) i j)) := by
    intro a j hj
    have := key (e0 '' {b | b.1 < a.1}) a.val 1 j (e0 a) (he a j hj)
      (by
        rintro _ ⟨b, hb', rfl⟩
        exact ⟨1, ⟨b.val, by omega⟩, hb', he b _ rfl⟩)
      (fun i hi => sup _ _ (e0 ⟨i.val, by omega⟩) ⟨_, hi, rfl⟩ (he _ i rfl))
    simp only [one_mul] at this
    exact this
  have k2 : ∀ (j : Fin I.n), j.val = ρ + k →
      (InMod I g (Set.range e0) ((I.fmat x - 1) *ᵥ z0) ↔
        ∀ i : Fin I.n, ρ ≤ i.val → ZMod' I g ((matIn I β x - 1) i j)) := by
    intro j hj
    have := key (Set.range e0) ρ 1 j z0 (hz j hj)
      (by
        rintro _ ⟨b, rfl⟩
        exact ⟨1, ⟨b.val, by omega⟩, b.2, he b _ rfl⟩)
      (fun i hi => sup _ _ (e0 ⟨i.val, hi⟩) ⟨_, rfl⟩ (he _ i rfl))
    simp only [one_mul] at this
    exact this
  have k3 : ∀ (a : Fin k) (j : Fin I.n), j.val = ρ + a.val →
      (InMod I g (Set.range e0 ∪ bw '' {b | b.1 < a.1}) ((I.fmat x - 1) *ᵥ bw a) ↔
        ∀ i : Fin I.n, ρ + a.val ≤ i.val → ZMod' I g (ew * (matIn I β x - 1) i j)) := by
    intro a j hj
    refine key (Set.range e0 ∪ bw '' {b | b.1 < a.1}) (ρ + a.val) ew j (bw a) (hb a j hj) ?_ ?_
    · rintro _ (⟨b, rfl⟩ | ⟨b, hb', rfl⟩)
      · exact ⟨1, ⟨b.val, by omega⟩, by simp only; omega, he b _ rfl⟩
      · have hb'' : b.val < a.val := hb'
        exact ⟨ew, ⟨ρ + b.val, by omega⟩, by simp only; omega, hb b _ rfl⟩
    · intro i hi
      by_cases h : i.val < ρ
      · have := sup (Set.range e0 ∪ bw '' {b | b.1 < a.1}) _ (e0 ⟨i.val, h⟩) (Or.inl ⟨_, rfl⟩) (he _ i rfl)
        rw [one_smul] at this
        exact Submodule.smul_mem _ (⟨ew, hew⟩ : IntAf I.F I.E) this
      · exact sup _ _ (bw ⟨i.val - ρ, by omega⟩) (Or.inr ⟨_, by show i.val - ρ < a.val; omega, rfl⟩)
          (hb _ i (by simp only; omega))
  constructor
  · rintro ⟨c1, c2, c3⟩
    refine ⟨fun i j hj hi => ?_, fun i j hj hi => ?_, fun i j hj hj' hi => ?_⟩
    · exact (k1 ⟨j.val, hj⟩ j rfl).1 (c1 _) i hi
    · exact (k2 j hj).1 c2 i hi
    · exact (k3 ⟨j.val - ρ, by omega⟩ j (by simp only; omega)).1 (c3 _) i (by simp only; omega)
  · rintro ⟨c1, c2, c3⟩
    refine ⟨fun a => ?_, ?_, fun a => ?_⟩
    · exact (k1 a ⟨a.val, by omega⟩ rfl).2 fun i hi => c1 i _ a.2 hi
    · exact (k2 ⟨ρ + k, by omega⟩ rfl).2 fun i hi => c2 i _ rfl hi
    · exact (k3 a ⟨ρ + a.val, by omega⟩ rfl).2 fun i hi => c3 i _ (by simp only; omega) (by simp only; omega) hi
end GlobalTheory.FlagBasis.Cong
