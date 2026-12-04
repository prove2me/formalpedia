-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MemQ.integral_iff_matrix_indefinite_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:33:18.970485+00:00
-- url     : https://prove2.me/submissions/76e2c132-2e06-4133-8475-eefc92378368

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_88.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndefiniteSideRowLatticeAdopted
import Theorems.hex_1a.hex_57.Thm_GlobalTheory_CompanionTheory_Mem_isCxBasis_coord
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2d.hex_ae.Thm_Formalism_L2_DIV_BlockDat_gaOp_mul
import Theorems.hex_5a.hex_61.Thm_Formalism_L2_DIV_BlockDat_lf_lvl_mul_good
import Theorems.hex_23.hex_84.Thm_Formalism_L2_DIV_BlockDat_lf_lvl_proj
import Theorems.hex_0b.hex_3b.Thm_Formalism_L2_DIV_BlockDat_lf_v_proj
import Theorems.hex_cc.hex_77.Thm_Formalism_L2_DIV_CSD_gaMat_eq_toMatrix
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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


section
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
end GlobalTheory.CompanionTheory.MemQ
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
end
section
open NumberField
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Mem
variable {K : Type} [Field K]
attribute [instance] Chain.inst1 Chain.inst2 Chain.inst3
namespace Chain
variable {m : ℕ} {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] (C : Chain m A B)
end Chain
end GlobalTheory.CompanionTheory.Mem
end
end
section
open NumberField GlobalTheory.CompanionTheory.Mem Formalism.DivisionValues
open scoped Matrix ComplexOrder
namespace GlobalTheory.CompanionTheory.Mem
end GlobalTheory.CompanionTheory.Mem
end
section
open NumberField GlobalTheory.CompanionTheory.Mem Formalism.DivisionValues Formalism.L2.DIV
open scoped Matrix ComplexOrder
namespace GlobalTheory.CompanionTheory.Mem
private theorem rv0_projection_identities {K : Type} [Field K] {n d d0 : ℕ} (A L : Matrix (Fin n) (Fin n) K)
    (E : Matrix (Fin n) (Fin d) K) (Pr : Matrix (Fin d) (Fin n) K)
    (E0 : Matrix (Fin n) (Fin d0) K) (Pr0 : Matrix (Fin d0) (Fin n) K)
    (hPE : Pr * E = 1) (hEP : E * Pr = L) (hP0 : Pr0 * E0 = 1) (hE0 : E0 * Pr0 = A * L)
    (hLAL : L * (A * L) = A * L) :
    Pr * A * E * (Pr * E0) = Pr * E0 ∧ E * (Pr * E0) = E0 ∧ E * (Pr * A * E) = A * E ∧
      E0 * Pr0 * E = A * E ∧ Pr * E0 * (Pr0 * E) = Pr * A * E := by
  have hLE : L * E = E := by rw [← hEP, Matrix.mul_assoc, hPE, Matrix.mul_one]
  have hALE0 : A * L * E0 = E0 := by rw [← hE0, Matrix.mul_assoc, hP0, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc Pr * A * E * (Pr * E0) = Pr * (A * (E * Pr)) * E0 := by simp only [Matrix.mul_assoc]
      _ = Pr * (E0 * Pr0) * E0 := by rw [hEP, hE0]
      _ = Pr * E0 * (Pr0 * E0) := by simp only [Matrix.mul_assoc]
      _ = Pr * E0 := by rw [hP0, Matrix.mul_one]
  · calc E * (Pr * E0) = L * (A * L * E0) := by rw [hALE0, ← Matrix.mul_assoc, hEP]
      _ = L * (A * L) * E0 := by simp only [Matrix.mul_assoc]
      _ = E0 := by rw [hLAL, hALE0]
  · calc E * (Pr * A * E) = L * A * (L * E) := by rw [hLE, ← hEP]; simp only [Matrix.mul_assoc]
      _ = L * (A * L) * E := by simp only [Matrix.mul_assoc]
      _ = A * E := by rw [hLAL, Matrix.mul_assoc, hLE]
  · rw [hE0, Matrix.mul_assoc, hLE]
  · calc Pr * E0 * (Pr0 * E) = Pr * (E0 * Pr0) * E := by simp only [Matrix.mul_assoc]
      _ = Pr * A * (L * E) := by rw [hE0]; simp only [Matrix.mul_assoc]
      _ = Pr * A * E := by rw [hLE]
end GlobalTheory.CompanionTheory.Mem
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
private theorem gaMat_mul {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
    {Pl0 : Type} (B : BlockDat K G Pl0) (a b : MonoidAlgebra K G) :
    B.S.gaMat B.r (a * b) = B.S.gaMat B.r a * B.S.gaMat B.r b := by
  rw [CSD.gaMat_eq_toMatrix, CSD.gaMat_eq_toMatrix, CSD.gaMat_eq_toMatrix, ← LinearMap.toMatrix_mul]
  congr 1
  exact LinearMap.ext fun φ => BlockDat.gaOp_mul B a b φ
private theorem v0_int_lemma_5 {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
    {Pl0 : Type} (B : BlockDat K G Pl0) (ℓ : Lvl K G) (v0 : InfinitePlace K) (s : ℕ) (hB : BlockHyp B ℓ v0 s)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (σ : K →+* ℂ)
    (j : (Fin (B.S.lvlDim B.r ℓ.P ℓ.ψ) → K) →ₛₗ[σ] W) (op : W →ₗ[ℂ] W) (hop : op ∘ₗ op = op)
    {O : Type} [CommRing O] {φO : O →+* ℂ} (M : Formalism.BasicNotions.Rows.OLat O φO W)
    (H : Matrix (Fin (B.S.lvlDim B.r ℓ.P ℓ.ψ)) (Fin (B.S.lvlDim B.r ℓ.P ℓ.ψ)) K)
    (hF : FormsTie σ j H (B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X)) op)
    (hM : OLatTie σ M j (B.S.lvlNab B.r ℓ.P ℓ.ψ)) (x : W) :
    ((∃ c : W → 𝓞 K, x = ∑ v ∈ M.gen, σ (c v : K) • v) ∧ x ∈ LinearMap.range op) ↔
      ∃ F ∈ B.Mt ℓ, x = j ((B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ).mulVec F) := by
  obtain ⟨⟨hPE, -⟩, hEP⟩ := BlockDat.lf_lvl_proj hB
  obtain ⟨⟨hP0E0, -⟩, hE0P0⟩ := BlockDat.lf_v_proj hB
  have hE0 : B.vE ℓ * B.vPr ℓ = B.S.gaMat B.r (idemOf ℓ.X) * B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ) :=
    hE0P0.trans (gaMat_mul B _ _)
  have hLAL : B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ) *
      (B.S.gaMat B.r (idemOf ℓ.X) * B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ)) =
      B.S.gaMat B.r (idemOf ℓ.X) * B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ) := by
    rw [← gaMat_mul, ← gaMat_mul]
    exact congrArg (B.S.gaMat B.r) (BlockDat.lf_lvl_mul_good hB)
  obtain ⟨hM1, hM2, hM3, hM4, hM5⟩ := GlobalTheory.CompanionTheory.Mem.rv0_projection_identities _ _ _ _ _ _ hPE hEP hP0E0 hE0 hLAL

  have hM1' : B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) * (B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ) =
      B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ := hM1
  have hM3' : B.S.lvlE B.r ℓ.P ℓ.ψ * B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) =
      B.S.gaMat B.r (idemOf ℓ.X) * B.S.lvlE B.r ℓ.P ℓ.ψ := hM3
  have hM5' : B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ * (B.vPr ℓ * B.S.lvlE B.r ℓ.P ℓ.ψ) =
      B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X) := hM5
  have hinj : Function.Injective j :=
    (GlobalTheory.CompanionTheory.Mem.isCxBasis_coord K σ _ W j ⟨hF.li, hF.span⟩).2.1
  constructor
  · rintro ⟨⟨c, hc⟩, z, hz⟩

    have hgen : ∀ v ∈ M.gen, ∃ y, j y = v := hM.1
    choose! pre hpre using hgen
    have hjy : j (∑ v ∈ M.gen, (c v : K) • pre v) = x := by
      rw [map_sum, hc]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [map_smulₛₗ, hpre v hv]
    set y := ∑ v ∈ M.gen, (c v : K) • pre v with hy
    have hyN : (B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y ∈ B.S.nabLat := (hM.2 y).2 ⟨c, by rw [hjy, hc]⟩

    have hfix : (B.S.lvlOp B.r ℓ.P ℓ.ψ (idemOf ℓ.X)).mulVec y = y := by
      apply hinj
      rw [← hF.op_eq, hjy, ← hz]
      exact LinearMap.congr_fun hop z
    have hAE : (B.S.gaMat B.r (idemOf ℓ.X) * B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y =
        (B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y := by
      conv_rhs => rw [← hfix]
      rw [Matrix.mulVec_mulVec, hM3']
    refine ⟨(B.vPr ℓ * B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y, ?_, ?_⟩
    · show (B.vE ℓ).mulVec ((B.vPr ℓ * B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec y) ∈ B.S.nabLat
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hM4, hAE]
      exact hyN
    · rw [Matrix.mulVec_mulVec, hM5', hfix, hjy]
  · rintro ⟨F, hF0, rfl⟩
    have hyN : (B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ).mulVec F ∈ B.S.lvlNab B.r ℓ.P ℓ.ψ := by
      show (B.S.lvlE B.r ℓ.P ℓ.ψ).mulVec ((B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ).mulVec F) ∈ B.S.nabLat
      rw [Matrix.mulVec_mulVec, hM2]
      exact hF0
    refine ⟨(hM.2 _).1 hyN, j ((B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ).mulVec F), ?_⟩
    rw [hF.op_eq, Matrix.mulVec_mulVec, hM1']
end GlobalTheory.CompanionTheory.MemQ
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
end GlobalTheory.CompanionTheory.MemQ
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
end GlobalTheory.CompanionTheory.MemQ
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
namespace GlobalTheory.CompanionTheory.MemQ
end GlobalTheory.CompanionTheory.MemQ
end
section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.L2.DIV Formalism.L2.Indef
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.Twist
end GlobalTheory.CompanionTheory.Twist
end
section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.L2.DIV Formalism.L2.Indef
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MemQ
namespace GlobalTheory.CompanionTheory.MemQ
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (m : ℕ) (A : FamIn D.what₂.LL G Pl0 T m) (EE : Type) [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (X : RowSide D EE) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (Zs : DefSub A.fam.amb) (S : IndefData (A.side P ψ Zs)) (tup : T → D.what₂.Tup) (eRR : (Fin S.D → D.what₂.LL) ≃ₗ[D.what₂.LL] X.RR.V) (jA : ∀ t, (Fin (rDim D A P ψ t) → D.what₂.LL) →ₛₗ[D.what₂.embLL] X.Amb (tup t)) (s : ℕ), A.fam.Ok s → RowSideDef3 D A X P ψ Zs S tup eRR jA → ∀ (t : T) (x : X.Amb (tup t)), ((∃ c : X.Amb (tup t) → 𝓞 D.what₂.LL, x = ∑ v ∈ (X.Mtilde (tup t)).gen, D.what₂.embLL (c v : D.what₂.LL) • v) ∧ x ∈ X.V0 (tup t)) ↔ ∃ F ∈ (A.side P ψ Zs).Mt t, x = jA t ((rV0 D A P ψ t).mulVec F) := by
  intro D G _ _ Pl0 T m A EE _ _ _ X P ψ Zs S tup eRR jA s hOk hX t x
  exact v0_int_lemma_5 (A.fam.R t) (A.fam.lvl P ψ) A.fam.v0 s ⟨hOk.conj, hOk.irr, hOk.what₂ t⟩ D.what₂.embLL (jA t)
    (X.eOp (tup t)) (X.eOp_idem (tup t)) (X.Mtilde (tup t)) _ (hX.forms t) (hX.Mtilde t) x
end GlobalTheory.CompanionTheory.MemQ
