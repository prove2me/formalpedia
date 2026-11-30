-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.coefGlue_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:50:55.366104+00:00
-- url     : https://prove2.me/submissions/365796b8-6f42-45a6-b16b-583cadc760c0

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
import Definitions.hex_6b.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_SumFinVal
import Definitions.hex_2f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalCharacterQuantumDet
import Definitions.hex_c5.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CoefficientGluing_CoefGlueHolds
import Theorems.hex_12.hex_1c.Thm_PositivityTheory_Rg_Cz_CGlue_bigM_kap
import Theorems.hex_9d.hex_21.Thm_PositivityTheory_Rg_Cz_CGlue_cx_mul
import Theorems.hex_0e.hex_46.Thm_PositivityTheory_Rg_Cz_CGlue_glRel_cx
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_5c.hex_bc.Thm_P2M_PositivityTheory_Rg_Cz_CGlue_pm_apply__c94cc9d97d61
import Theorems.hex_b4.hex_61.Thm_PositivityTheory_Rg_Cz_CGlue_arith
import Theorems.hex_78.hex_f9.Thm_PositivityTheory_Rg_Cz_CGlue_cas_shift
import Theorems.hex_1b.hex_ba.Thm_PositivityTheory_Rg_Cz_CGlue_sum_shift
import Theorems.hex_01.hex_8b.Thm_PositivityTheory_Rg_Cz_CGlue_tE_diag_sum
import Theorems.hex_6f.hex_2a.Thm_PositivityTheory_Rg_Cz_CGlue_tmap_actT
import Theorems.hex_e1.hex_07.Thm_PositivityTheory_Rg_Cz_CGlue_tmap_ne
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct Classical
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open CGlue
namespace PositivityTheory.Rg.Cz
theorem _root_.solution : CoefGlue := by
  intro hCB hBR hBC hSum hCo hCV E _ _ _ a π l s hch hKT
  obtain ⟨q, N, lab, col, b, tl, η, hcl, htab, htl, hw, hinv, hanti, halt⟩ := hKT
  obtain ⟨ω₀, hω0, hcoc, hω0a⟩ := hCo E a π.V (fun k => π.op (.cpt k)) q N lab tl η htl hinv halt
  obtain ⟨X, hX⟩ : ∃ X, ω₀ X ≠ 0 := by
    by_contra h; push_neg at h; exact hω0 (AlternatingMap.ext h)
  obtain ⟨I₀, hI⟩ : ∃ I, ω₀ X I ≠ 0 := by
    by_contra h; push_neg at h; exact hX (funext h)
  obtain ⟨lam, hlam⟩ : ∃ lam : π.V →ₗ[ℂ] ℂ, lam (ω₀ X I₀) ≠ 0 := by
    by_contra h; push_neg at h; exact hI ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
  set v₀ : TV a ℂ (Fin q) := fun I => lam (ω₀ X I) with hv₀
  have hv₀D : v₀ ∈ colAnti (n := a) col := by
    intro p p' h1 h2
    funext I
    have := congrFun (hω0a p p' (hanti p p' h1 h2) X) I
    simp only [pm_apply'] at this ⊢
    simp [hv₀, this]
  have hv₀0 : v₀ ≠ 0 := fun h => hlam (congrFun h I₀)
  have hDst : ∀ y, ∀ v ∈ colAnti (n := a) col, bigM lab s y *ᵥ v ∈ colAnti (n := a) col := by
    intro y v hv p p' h1 h2
    rw [← (hBC E a (Fin q) lab s).2 y p p' (hcl p p' h1) v, hv p p' h1 h2, Matrix.mulVec_neg]
  have hrep := hBR E a (Fin q) lab s
  obtain ⟨Ξ, J, hJJ, hJD, hJv, hRJ, hJR, hdJ⟩ :=
    hSum E a (Fin q → Fin a) (bigM lab s) (bigD lab s) hrep (colAnti col) hDst v₀ hv₀D hv₀0
  have hdm : ∀ Y, Ξ.dmat Y = Jᴴ * bigD lab s Y * J := by
    intro Y; rw [Matrix.mul_assoc, hdJ, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have hcx : ∀ τ i j, cx τ (⇑Ξ.dmat) i j = Jᴴ * cx τ (bigD lab s) i j * J := by
    intro τ i j
    rw [Matrix.mul_assoc, cx_mul τ (bigD lab s) (⇑Ξ.dmat) J hdJ, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  let ω : Herm E a [⋀^Fin N]→ₗ[ℝ] (π.V ⊗[ℂ] (Fin Ξ.d → ℂ)) :=
    ((tmap Jᴴ).restrictScalars ℝ).compAlternatingMap ω₀
  refine ⟨Ξ, N, ω, ⟨?_, fun τ => ?_⟩, ?_, ?_⟩
  · intro Y
    rw [hdm, hdm, hrep.dstar]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · have hBC1 := (hBC E a (Fin q) lab s).1 τ
    obtain ⟨htr, hcas⟩ := hCV a π.V (cx τ (lieOp π)) (fun k => (l τ k : ℂ)) (glRel_cx π τ) (hch τ)
    obtain ⟨w, hw'⟩ := hw τ
    set ν : Fin a → ℕ := fun i => ((fib lab τ).filter fun p => b p = i).card with hν
    have hνeq : ∀ i, s - l τ (w i) = (ν i : ℤ) + (i : ℕ) := by
      intro i; rw [hw' i, hν]; simp only [fib, Finset.filter_filter]
    have hsumν : ∑ i, (ν i : ℝ) = (fib lab τ).card := by
      rw [hν]; exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (b p))).symm
    have ht : ∑ k, ((l τ k : ℝ) + (k : ℕ)) = a * s - (fib lab τ).card := by
      rw [sum_shift a s ν (l τ) w hνeq, hsumν]
    refine ⟨∑ k, (((l τ k : ℝ) + ((a : ℝ) - 1) / 2) ^ 2 - (((a : ℝ) - 1) / 2 - (k : ℕ)) ^ 2),
      ∑ k, ((l τ k : ℝ) + (k : ℕ)), ?_, ?_, ?_, ?_⟩
    · rw [hcas]; push_cast; rfl
    · rw [htr]; push_cast; rfl
    · have hsumB : ∑ i, cx τ (bigD lab s) i i = (((fib lab τ).card : ℂ) - a * s) • (1 : Matrix (Fin q → Fin a) (Fin q → Fin a) ℂ) := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun f => ?_
        simp only [Matrix.toLin'_apply, Matrix.sum_mulVec, hBC1, Finset.sum_sub_distrib, tE_diag_sum,
          Matrix.smul_mulVec, Matrix.one_mulVec]
        simp only [if_pos rfl, if_true, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℂ]
        module
      rw [Finset.sum_congr rfl fun i _ => hcx τ i i, ← Matrix.sum_mul, ← Matrix.mul_sum, hsumB, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, hJJ, Algebra.algebraMap_eq_smul_one, ht]
      push_cast
      ring_nf
    · intro v
      have hfD : J *ᵥ v ∈ colAnti (n := a) col := hJD v
      set Cb : Matrix (Fin q → Fin a) (Fin q → Fin a) ℂ :=
        ∑ i, ∑ j, cx τ (bigD lab s) i j * cx τ (bigD lab s) j i with hCb
      have hCasM : ∑ i, ∑ j, cx τ (⇑Ξ.dmat) i j * cx τ (⇑Ξ.dmat) j i = Jᴴ * Cb * J := by
        rw [hCb]
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hcx τ i j, Matrix.mul_assoc, ← cx_mul τ (bigD lab s) (⇑Ξ.dmat) J hdJ j i]
        simp only [Matrix.mul_assoc]
      have hvv : star v ⬝ᵥ v = star (J *ᵥ v) ⬝ᵥ (J *ᵥ v) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
      have hquad : ∀ C : Matrix (Fin q → Fin a) (Fin q → Fin a) ℂ,
          star v ⬝ᵥ ((Jᴴ * C * J) *ᵥ v) = star (J *ᵥ v) ⬝ᵥ (C *ᵥ (J *ᵥ v)) := by
        intro C
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      have hC : Cb *ᵥ (J *ᵥ v) =
          (∑ i, ∑ j, tE (fib lab τ) (0 : Fin a → Fin a → Module.End ℂ ℂ) i j * tE (fib lab τ) 0 j i :
            Module.End ℂ (TV a ℂ (Fin q))) (J *ᵥ v) -
            (2 * (s : ℂ) * (fib lab τ).card - a * (s : ℂ) ^ 2) • (J *ᵥ v) := by
        rw [← cas_shift, hCb]
        simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, hBC1]
      have hcolS : ∀ p p', col p = col p' → (p ∈ fib lab τ ↔ p' ∈ fib lab τ) := by
        intro p p' h; simp [fib, hcl p p' h]
      have hb := hCB a (Fin q) ℕ col b (fib lab τ) htab hcolS (J *ᵥ v) hfD
      have har := arith a s ν (l τ) w hνeq
      rw [hCasM, hquad, hvv, hC, dotProduct_sub, dotProduct_smul, ← har, hsumν]
      rw [show (2 * (s : ℂ) * (fib lab τ).card - a * (s : ℂ) ^ 2) =
        ((2 * (s : ℝ) * (fib lab τ).card - a * (s : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
      rw [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, sub_mul]
      linarith [hb]
  · intro k Y
    change tmap Jᴴ (ω₀ fun i => adHerm k (Y i)) = tensorK π Ξ k (tmap Jᴴ (ω₀ Y))
    rw [hcoc k Y]
    refine tmap_actT lab (kap E a) (fun k => π.op (.cpt k)) k Jᴴ _ ?_ (ω₀ Y)
    rw [← bigM_kap lab s k]
    exact hJR _
  · intro h0
    exact tmap_ne Jᴴ (ω₀ X) lam hJv (by simpa [ω] using congrArg (fun f => f X) h0)
end PositivityTheory.Rg.Cz
