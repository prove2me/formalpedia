-- Prove2me | solution 1 for GlobalTheory.StdDual.std_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:29.352052+00:00
-- url     : https://prove2.me/submissions/e3d01364-3cea-4423-b0f7-ce69a3bd4b64

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_f2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StdWeylLatticesFgAndSpanCoeffSpace
import Definitions.hex_69.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitriMonomialOfLowerTri
import Definitions.hex_b0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowerTriOfInterlaced
import Definitions.hex_92.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockQWordRowActAdj
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowerTriIntegral
import Definitions.hex_d2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyWordMemDualWeyl
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Theorems.hex_cf.hex_30.Thm_GlobalTheory_StdDual_dual_span_iff
import Theorems.hex_bc.hex_d2.Thm_GlobalTheory_StdDual_linInd_of_dual
import Theorems.hex_23.hex_55.Thm_GlobalTheory_StdDual_span_image_eq
import Theorems.hex_5d.hex_8d.Thm_GlobalTheory_StdDual_dualWeyl_toK
import Theorems.hex_29.hex_c6.Thm_GlobalTheory_StdDual_weyl_toK
import Theorems.hex_fb.hex_77.Thm_GlobalTheory_StdDual_exists_dual_bases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_d2.hex_c4.Thm_Formalism_GradedWeylDivisibility_sSIdxFinite
import Theorems.hex_97.hex_b0.Thm_Formalism_GradedWeylDivisibility_tensorBasis
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_7a.Thm_Formalism_L2_Col_map_extremal
import Theorems.hex_78.hex_50.Thm_Formalism_L2_DIV_fockL_apply
import Theorems.hex_c1.hex_25.Thm_Formalism_L2_DIV_fockSQ
import Theorems.hex_f9.hex_25.Thm_Formalism_L2_DIV_fockSymTensor_holds
import Theorems.hex_bb.hex_a1.Thm_Formalism_L2_DIV_map_extremal
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_e4.hex_a7.Thm_Formalism_L2_DIV_pairP_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_StdLatSpan_std_fg_span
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
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.StdDual
namespace GlobalTheory.StdDual
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n) (x : Pol K ι n), x ∈ VV K lam → ((∀ y ∈ delStd K lam, pairP lam (fun _ => 1) y x ∈ (algebraMap (𝓞 K) K).range) ↔ x ∈ nabStd K lam) ∧ ((∀ y ∈ nabStd K lam, pairP lam (fun _ => 1) y x ∈ (algebraMap (𝓞 K) K).range) ↔ x ∈ delStd K lam) := by
  classical
  intro K _ _ _ ι _ n lam x hx
  haveI : ∀ τ, Fintype (Formalism.GradedWeylDivisibility.ssIdx n n (lam τ).natW) :=
    fun τ => (Formalism.GradedWeylDivisibility.sSIdxFinite n n _).fintype
  choose b d hb hd hbd using fun τ => exists_dual_bases n (lam τ).natW (natW_antitone (lam τ))
  set φ := algebraMap ℚ K with hφ
  have hne : ∀ τ, fockS (extremal K n (lam τ)) (extremal K n (lam τ)) ≠ 0 := by
    intro τ
    rw [← map_extremal φ, fockSQ K]
    exact (map_ne_zero φ).mpr
      ((Formalism.GradedWeylDivisibility.fockQPos _ _ (extremal ℚ n (lam τ))).2 (Formalism.GradedWeylDivisibility.hwNe ℚ n n le_rfl _)).ne'
  have h1 : ∀ τ i j, fockL (MvPolynomial.map φ (b τ i)) (MvPolynomial.map φ (d τ j)) =
      if i = j then fockS (extremal K n (lam τ)) (extremal K n (lam τ)) else 0 := by
    intro τ i j
    rw [fockL_apply, ← map_extremal φ, fockSQ K, fockSQ K, hbd]
    split_ifs
    · rfl
    · exact map_zero _
  have h2 : ∀ τ i j, fockL (MvPolynomial.map φ (d τ i)) (MvPolynomial.map φ (b τ j)) =
      if i = j then fockS (extremal K n (lam τ)) (extremal K n (lam τ)) else 0 := by
    intro τ i j
    rw [fockL_apply, fockSQ K, (Formalism.GradedWeylDivisibility.fockQPos _ _ _).1, ← fockSQ K, ← fockL_apply, h1]
    simp only [eq_comm]
  have hbK : ∀ τ, Submodule.span (𝓞 K) (Set.range fun i => MvPolynomial.map φ (b τ i)) =
      (nablaSq (𝓞 K) n (lam τ)).map (toK K _) := by
    intro τ
    unfold nablaSq
    rw [dualWeyl_toK, ← span_image_eq _ _ (hb τ), ← Set.range_comp]
    rfl
  have hdK : ∀ τ, Submodule.span (𝓞 K) (Set.range fun i => MvPolynomial.map φ (d τ i)) =
      (delSq (𝓞 K) n (lam τ)).map (toK K _) := by
    intro τ
    unfold delSq
    rw [weyl_toK, ← span_image_eq _ _ (hd τ), ← Set.range_comp]
    rfl
  have hB : Submodule.span (𝓞 K) (Set.range fun i : (∀ τ, Formalism.GradedWeylDivisibility.ssIdx n n (lam τ).natW) =>
      ten fun τ => MvPolynomial.map φ (b τ (i τ))) = nabStd K lam :=
    (Formalism.GradedWeylDivisibility.tensorBasis (𝓞 K) K ι n n _ _ (fun τ i => MvPolynomial.map φ (b τ i))
      (fun τ => linInd_of_dual fockL _ _ _ (hne τ) (h2 τ)) hbK).2
  have hD : Submodule.span (𝓞 K) (Set.range fun i : (∀ τ, Formalism.GradedWeylDivisibility.ssIdx n n (lam τ).natW) =>
      ten fun τ => MvPolynomial.map φ (d τ (i τ))) = delStd K lam :=
    (Formalism.GradedWeylDivisibility.tensorBasis (𝓞 K) K ι n n _ _ (fun τ i => MvPolynomial.map φ (d τ i))
      (fun τ => linInd_of_dual fockL _ _ _ (hne τ) (h1 τ)) hdK).2
  have hpair : ∀ f g : ∀ τ, Formalism.GradedWeylDivisibility.ssIdx n n (lam τ).natW → MvPolynomial (Fin n × Fin n) K,
      (∀ τ i j, fockL (f τ i) (g τ j) =
        if i = j then fockS (extremal K n (lam τ)) (extremal K n (lam τ)) else 0) →
      ∀ i j : (∀ τ, Formalism.GradedWeylDivisibility.ssIdx n n (lam τ).natW),
        pairP lam (fun _ => 1) (ten fun τ => f τ (i τ)) (ten fun τ => g τ (j τ)) = if i = j then 1 else 0 := by
    intro f g h i j
    have hg : gramTw lam (fun _ : ι => (1 : Matrix (Fin n) (Fin n) K)) = 1 := by
      unfold gramTw
      simp
    rw [pairP_apply, hg]
    simp only [Matrix.transpose_one]
    rw [blockAct_one, AlgHom.id_apply, fockL_apply, fockSymTensor_holds K ι n]
    simp only [← fockL_apply (f _ _), h]
    split_ifs with hij
    · subst hij
      simp only [if_true]
      exact div_mul_cancel₀ 1 (Finset.prod_ne_zero_iff.mpr fun τ _ => hne τ)
    · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hij
      rw [Finset.prod_eq_zero (Finset.mem_univ τ) (if_neg hτ), mul_zero]
  have hc : ∀ a ∈ (algebraMap (𝓞 K) K).range, starRingEnd K a ∈ (algebraMap (𝓞 K) K).range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨_, (RingOfIntegers.isIntegral_coe a).map (starRingEnd K).toIntAlgHom⟩, rfl⟩
  obtain ⟨-, -, hs1, hs2⟩ := GlobalTheory.StdLatSpan.std_fg_span K ι n lam
  rw [← hB, Submodule.span_span_of_tower] at hs1
  rw [← hD, Submodule.span_span_of_tower] at hs2
  rw [← hB, ← hD]
  exact ⟨dual_span_iff hc _ _ _ (hpair _ _ h2) x (hs1 ▸ hx), dual_span_iff hc _ _ _ (hpair _ _ h1) x (hs2 ▸ hx)⟩
end GlobalTheory.StdDual
