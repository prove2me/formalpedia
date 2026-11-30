-- Prove2me | solution 1 for P2M_CompanionTheory_RgGu_NR_DerEq_ker_Q__ff2f1709f9d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:39:48.39544+00:00
-- url     : https://prove2.me/submissions/3d29d6c4-33f3-4712-9588-a56215750a72

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Mathlib
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_49.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZeroStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_95.hex_a6.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ComapTwKer
import Theorems.hex_8e.hex_ae.Thm_CompanionTheory_RgGu_NR_DerEq_comap_twKer
import Theorems.hex_32.hex_81.Thm_CompanionTheory_RgGu_NR_DerEq_emb_val
import Theorems.hex_31.hex_76.Thm_CompanionTheory_RgGu_NR_DerEq_one_std
import Theorems.hex_05.hex_61.Thm_CompanionTheory_RgGu_NR_DerEq_inU_of_mem
import Theorems.hex_2d.hex_e7.Thm_CompanionTheory_RgGu_NR_DerEq_mem_of_inU
import Theorems.hex_e6.hex_f6.Thm_CompanionTheory_RgGu_NR_DerEq_derChar_val
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_23.hex_d8.Thm_GlobalTheory_CompanionTheory_BZMirStep_mem_colFix_iff
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.DerEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.RgGu.NR.DerEq
theorem _root_.solution (ψ : AddChar k Circle) {n t N : ℕ} (h : n + t = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) :
    LinearMap.ker (Q' k ψ h π) = twKer π (derUnip k N n) (derChar k ψ N n) := by
  have H := comap_twKer π (unipRad k (two (stdSum h))) 1 (jacU₂ (stdSum h) π) (emb₂ k (stdSum h)) (fun _ _ => rfl)
    (rightUnip k n t) (rightWhit k ψ n t) (derUnip k N n) (derChar k ψ N n) ?_ ?_ ?_
  · ext v
    have e1 := Submodule.ext_iff.1 H v
    rw [Submodule.mem_comap] at e1
    rw [LinearMap.mem_ker, ← e1]
    exact Submodule.Quotient.mk_eq_zero _
  ·
    intro u
    have hU := inU_of_mem h u.2
    have hmem : (u : GL (Fin N) k) ∈ derUnip k N n := by
      refine ⟨(mem_unipB k).2 ⟨fun i l hli => ?_, fun i => ?_⟩, (GlobalTheory.CompanionTheory.BZMirStep.mem_colFix_iff _).2 fun i l hl => ?_⟩
      · rw [hU i l (by omega)]
        exact Matrix.one_apply_ne (fun e => by rw [e] at hli; exact lt_irrefl _ hli)
      · rw [hU i i (by omega)]
        exact Matrix.one_apply_eq i
      · exact hU i l (by omega)
    refine ⟨hmem, ?_⟩
    rw [derChar_val]
    have : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => (p.2 : ℕ) = p.1 + 1 ∧ n ≤ (p.1 : ℕ)),
        (((⟨(u : GL (Fin N) k), hmem⟩ : derUnip k N n) : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hp).2
      show ((u : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) p.1 p.2 = 0
      rw [hU p.1 p.2 (by omega)]
      exact Matrix.one_apply_ne (fun e => by rw [e] at h1; omega)
    rw [this]
    simp
  ·
    intro a
    obtain ⟨⟨a1, w⟩, ha⟩ := a
    have ha1 : a1 = 1 := Subgroup.mem_bot.1 (Subgroup.mem_prod.1 ha).1
    have hw : w ∈ unipB k (Fin t) := (Subgroup.mem_prod.1 ha).2
    subst ha1
    obtain ⟨hw1, hw2⟩ := (mem_unipB k).1 hw
    have hent : ∀ a b : Fin n ⊕ Fin t, (emb₂ k (stdSum h) (1, w) : Matrix (Fin N) (Fin N) k) (stdSum h a) (stdSum h b) =
        fromBlocks (1 : Matrix (Fin n) (Fin n) k) 0 0 (w : Matrix (Fin t) (Fin t) k) a b := by
      intro a b; rw [emb_val]; rfl
    have hmem : emb₂ k (stdSum h) (1, w) ∈ derUnip k N n := by
      refine ⟨(mem_unipB k).2 ⟨fun i l hli => ?_, fun i => ?_⟩, (GlobalTheory.CompanionTheory.BZMirStep.mem_colFix_iff _).2 fun i l hl => ?_⟩
      · obtain ⟨a, rfl⟩ := (stdSum h).surjective i
        obtain ⟨b, rfl⟩ := (stdSum h).surjective l
        rw [hent]
        rcases a with a | a <;> rcases b with b | b
        · simp only [fromBlocks_apply₁₁]
          exact Matrix.one_apply_ne (fun e => by subst e; exact lt_irrefl _ hli)
        · rfl
        · rfl
        · simp only [fromBlocks_apply₂₂]
          exact hw1 a b (by rw [Fin.lt_iff_val_lt_val] at hli ⊢; simp at hli; omega)
      · obtain ⟨a, rfl⟩ := (stdSum h).surjective i
        rw [hent]
        rcases a with a | a
        · simp
        · simp [hw2 a]
      · obtain ⟨a, rfl⟩ := (stdSum h).surjective i
        obtain ⟨b, rfl⟩ := (stdSum h).surjective l
        rw [hent, one_std]
        rcases b with b | b
        · rcases a with a | a <;> simp [Matrix.one_apply]
        · simp at hl
    refine ⟨hmem, ?_⟩
    rw [derChar_val]
    show _ = Circle.toUnits (ψ (∑ p ∈ Finset.univ.filter (fun p : Fin t × Fin t => (p.2 : ℕ) = p.1 + 1),
      (w : Matrix (Fin t) (Fin t) k) p.1 p.2))
    congr 2
    refine Finset.sum_bij' (fun q hq => (⟨(q.1 : ℕ) - n, ?_⟩, ⟨(q.2 : ℕ) - n, ?_⟩))
      (fun p _ => ((stdSum h (Sum.inr p.1)), (stdSum h (Sum.inr p.2)))) ?_ ?_ ?_ ?_ ?_
    · have := (Finset.mem_filter.1 hq).2; have := q.1.2; omega
    · have := (Finset.mem_filter.1 hq).2; have := q.2.2; omega
    · intro q hq
      have := (Finset.mem_filter.1 hq).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro p hp
      have := (Finset.mem_filter.1 hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stdSum_inr]
      omega
    · intro q hq
      have := (Finset.mem_filter.1 hq).2
      ext <;> simp <;> omega
    · intro p hp
      ext <;> simp
    · intro q hq
      have := (Finset.mem_filter.1 hq).2
      have e1 : q.1 = stdSum h (Sum.inr ⟨(q.1 : ℕ) - n, by have := q.1.2; omega⟩) := by ext; simp; omega
      have e2 : q.2 = stdSum h (Sum.inr ⟨(q.2 : ℕ) - n, by have := q.2.2; omega⟩) := by ext; simp; omega
      show (emb₂ k (stdSum h) (1, w) : Matrix (Fin N) (Fin N) k) q.1 q.2 = _
      conv_lhs => rw [e1, e2]
      rw [hent]
      rfl
  ·
    intro u
    obtain ⟨hu1, hu2⟩ := (mem_unipB k).1 u.2.1
    have hcol := (GlobalTheory.CompanionTheory.BZMirStep.mem_colFix_iff _).1 u.2.2
    let D : Matrix (Fin t) (Fin t) k := fun x y =>
      ((u : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) (stdSum h (Sum.inr x)) (stdSum h (Sum.inr y))
    have hDl : ∀ x y, y < x → D x y = 0 := fun x y hxy =>
      hu1 _ _ (by rw [Fin.lt_iff_val_lt_val]; simp; exact hxy)
    have hDd : ∀ x, D x x = 1 := fun x => hu2 _
    have hdet : D.det = 1 := by
      rw [Matrix.det_of_upperTriangular (fun x y hxy => hDl x y hxy)]
      simp [hDd]
    have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).2 (by rw [hdet]; exact isUnit_one)
    let Dg : GL (Fin t) k := hD.unit
    have hDg : Dg ∈ unipB k (Fin t) := (mem_unipB k).2 ⟨hDl, hDd⟩
    let a : rightUnip k n t := ⟨(1, Dg), Subgroup.mem_prod.2 ⟨Subgroup.one_mem _, hDg⟩⟩
    have hDinv : D * ((Dg⁻¹ : GL (Fin t) k) : Matrix (Fin t) (Fin t) k) = 1 := by
      show ((Dg : GL (Fin t) k) : Matrix (Fin t) (Fin t) k) * _ = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmemU : (u : GL (Fin N) k) * (emb₂ k (stdSum h) (1, Dg))⁻¹ ∈ unipRad k (two (stdSum h)) := by
      apply mem_of_inU h
      intro i l hil
      rw [← map_inv, Prod.inv_mk, inv_one, Units.val_mul, Matrix.mul_apply,
        ← (stdSum h).sum_comp, Fintype.sum_sum_type]
      obtain ⟨b, rfl⟩ := (stdSum h).surjective l
      have hent : ∀ c : Fin n ⊕ Fin t, (emb₂ k (stdSum h) (1, Dg⁻¹) : Matrix (Fin N) (Fin N) k) (stdSum h c)
          (stdSum h b) = fromBlocks (1 : Matrix (Fin n) (Fin n) k) 0 0
            ((Dg⁻¹ : GL (Fin t) k) : Matrix (Fin t) (Fin t) k) c b := fun c => by rw [emb_val]; rfl
      simp only [hent]
      rcases b with b | b
      · simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
          Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact hcol i _ (by simp)
      · obtain ⟨a', rfl⟩ := (stdSum h).surjective i
        rcases a' with a' | a'
        · exact absurd ⟨by simp [a'.2], by simp⟩ hil
        · simp only [fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
            Finset.sum_const_zero, zero_add]
          rw [one_std]
          have := congrFun (congrFun hDinv a') b
          rw [Matrix.mul_apply] at this
          simpa [Matrix.one_apply] using this
    exact ⟨⟨_, hmemU⟩, a, by simp [a]⟩
end CompanionTheory.RgGu.NR.DerEq
