-- Prove2me | solution 1 for GlobalTheory.StdDual.exists_dual_bases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:58:41.379882+00:00
-- url     : https://prove2.me/submissions/65f37605-aaf4-40af-b69c-f63beae59ca8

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
import Theorems.hex_05.hex_09.Thm_GlobalTheory_StdDual_dualWeyl_eq
import Theorems.hex_de.hex_fa.Thm_GlobalTheory_StdDual_dualWeyl_intQ
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_StdDual_weyl_intQ
import Theorems.hex_6a.hex_1c.Thm_GlobalTheory_StdDual_weylEqDualNabla
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_bf.Thm_Formalism_GradedWeylDivisibility_fockQPos
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_34.hex_a8.Thm_Formalism_GradedWeylDivisibility_sSBasis
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_17.hex_a2.Thm_Formalism_L2_DIV_ps_fockL_rat
import Theorems.hex_29.hex_73.Thm_Formalism_L2_DIV_ps_gram_det_ne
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
theorem _root_.solution (n : ℕ) (ν : Fin n → ℕ) (hν : Antitone ν) [Fintype (Formalism.GradedWeylDivisibility.ssIdx n n ν)]
    [DecidableEq (Formalism.GradedWeylDivisibility.ssIdx n n ν)] :
    ∃ b d : Formalism.GradedWeylDivisibility.ssIdx n n ν → MvPolynomial (Fin n × Fin n) ℚ,
      Submodule.span ℤ (Set.range b) = Submodule.span ℤ (bidSet ℚ n ν) ∧
      Submodule.span ℤ (Set.range d) = Submodule.span ℤ (wordSet ℚ n ν) ∧
      ∀ i j, Formalism.GradedWeylDivisibility.fockQ (b i) (d j) =
        if i = j then Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ (le_refl n) ν) (Formalism.GradedWeylDivisibility.hw ℚ (le_refl n) ν) else 0 := by
  obtain ⟨bZ, ⟨hli, hsp, -⟩, -⟩ := Formalism.GradedWeylDivisibility.sSBasis ℤ n n ν
  set N := Formalism.GradedWeylDivisibility.fockQ (Formalism.GradedWeylDivisibility.hw ℚ (le_refl n) ν) (Formalism.GradedWeylDivisibility.hw ℚ (le_refl n) ν) with hN
  have hN0 : N ≠ 0 :=
    ((Formalism.GradedWeylDivisibility.fockQPos _ _ (Formalism.GradedWeylDivisibility.hw ℚ (le_refl n) ν)).2 (Formalism.GradedWeylDivisibility.hwNe ℚ n n le_rfl _)).ne'
  set b : Formalism.GradedWeylDivisibility.ssIdx n n ν → MvPolynomial (Fin n × Fin n) ℚ := fun i => Formalism.GradedWeylDivisibility.intQ n n (bZ i) with hb
  have hbsp : Submodule.span ℤ (Set.range b) = (Formalism.GradedWeylDivisibility.dualWeyl ℤ n n ν).map (Formalism.GradedWeylDivisibility.intQ n n) := by
    rw [← hsp, Submodule.map_span, ← Set.range_comp]
    rfl
  have hbli : LinearIndependent ℚ b := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    refine hli.map' (Formalism.GradedWeylDivisibility.intQ n n) (LinearMap.ker_eq_bot.mpr ?_)
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hbQ : Submodule.span ℚ (Set.range b) = Formalism.GradedWeylDivisibility.dualWeyl ℚ n n ν := by
    rw [dualWeyl_eq, ← Submodule.span_span_of_tower ℤ ℚ (Set.range b), hbsp, dualWeyl_intQ,
      Submodule.span_span_of_tower]
  have hdet := ps_gram_det_ne b hbli
  set Q : Matrix (Formalism.GradedWeylDivisibility.ssIdx n n ν) (Formalism.GradedWeylDivisibility.ssIdx n n ν) ℚ :=
    Matrix.of fun i j => Formalism.GradedWeylDivisibility.fockQ (b i) (b j) with hQ
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet
  set d : Formalism.GradedWeylDivisibility.ssIdx n n ν → MvPolynomial (Fin n × Fin n) ℚ := fun j => ∑ k, (N * Q⁻¹ k j) • b k with hd
  have hbd : ∀ i j, fockL (b i) (d j) = if i = j then N else 0 := by
    intro i j
    have e := congrFun (congrFun (Matrix.mul_nonsing_inv Q hQu) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    have e2 : fockL (b i) (d j) = N * ∑ k, Q i k * Q⁻¹ k j := by
      simp only [hd, map_sum, map_smul, smul_eq_mul, ps_fockL_rat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hQ, Matrix.of_apply]
      ring
    rw [e2, e]
    split_ifs <;> simp
  have hdb : Submodule.span ℚ (Set.range d) = Formalism.GradedWeylDivisibility.dualWeyl ℚ n n ν := by
    rw [← hbQ]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have e : b i = ∑ j, (N⁻¹ * Q j i) • d j := by
        simp only [hd, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have : ∀ k, ∑ j, (N⁻¹ * Q j i * (N * Q⁻¹ k j)) • b k = (if k = i then (1 : ℚ) else 0) • b k := by
          intro k
          have e := congrFun (congrFun (Matrix.nonsing_inv_mul Q hQu) k) i
          rw [Matrix.mul_apply, Matrix.one_apply] at e
          rw [← Finset.sum_smul, ← e]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          field_simp
        simp [this]
      rw [e]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨b, d, by rw [hbsp, dualWeyl_intQ], ?_, fun i j => by rw [← ps_fockL_rat, hbd]⟩
  rw [← weyl_intQ, weylEqDualNabla n n le_rfl ν hν, ← hbsp]
  have key := dual_span_iff (R := ℤ) (K := ℚ) (c := starRingEnd ℚ) (fun a ha => by simpa using ha)
    (N⁻¹ • fockL (K := ℚ) (σ := Fin n × Fin n)) b d (by
      intro i j
      simp only [LinearMap.smul_apply, hbd, smul_eq_mul]
      split_ifs
      · exact inv_mul_cancel₀ hN0
      · exact mul_zero _)
  have tr : ∀ x y : MvPolynomial (Fin n × Fin n) ℚ,
      (N⁻¹ • fockL (K := ℚ) (σ := Fin n × Fin n)) y x ∈ (algebraMap ℤ ℚ).range ↔
        ∃ z : ℤ, Formalism.GradedWeylDivisibility.fockQ x y = z * N := by
    intro x y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, ps_fockL_rat, smul_eq_mul, (Formalism.GradedWeylDivisibility.fockQPos _ x y).1]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [eq_intCast] at hz
      rw [hz]
      field_simp
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [eq_intCast, hz]
      field_simp
  ext x
  constructor
  · intro hx
    have hx' : x ∈ Submodule.span ℚ (Set.range d) := Submodule.span_le_restrictScalars ℤ ℚ _ hx
    exact ⟨hdb ▸ hx', fun y hy => (tr x y).mp ((key x hx').mpr hx y hy)⟩
  · rintro ⟨hx1, hx2⟩
    exact (key x (hdb ▸ hx1)).mp fun y hy => (tr x y).mpr (hx2 y hy)
end GlobalTheory.StdDual
