-- Prove2me | solution 1 for GlobalTheory.ScalInt.isScal_of_normalises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:40.25076+00:00
-- url     : https://prove2.me/submissions/322692cc-e258-46b6-a62d-29d293e81c5e

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymEdgeStableSubmoduleEqTopStatement
import Definitions.hex_b6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmulStatement
import Definitions.hex_ca.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevel
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ScalInt_exists_normalise
import Theorems.hex_16.hex_f8.Thm_GlobalTheory_ScalInt_one_add_unit
import Theorems.hex_58.hex_48.Thm_GlobalTheory_ScalInt_gl_of_int
import Theorems.hex_c6.hex_2f.Thm_GlobalTheory_ScalInt_mul_single_mul_apply
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_ScalInt_mem_unipSym_of
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_39.hex_6f.Thm_GlobalTheory_LevNorm_edgeVal_one
import Theorems.hex_f3.hex_5a.Thm_GlobalTheory_T_ker_reduction_le_range_reduction_of_mul_eq_smul
import Theorems.hex_f9.hex_67.Thm_GlobalTheory_T_symEdge_stable_submodule_eq_top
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
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.ScalInt
namespace GlobalTheory.ScalInt
theorem _root_.solution (K : Type) [Field K] (O : ValuationSubring K) (k : Type) [Field k] (r : O →+* k)
    (hr : Function.Surjective r) (n ρ κ : ℕ) (hn : n = 2 * ρ + κ + 1) (hρ : 1 ≤ ρ) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (a : Fin n → Fin n → k) (ha : ∀ i j, symEdge ρ κ i j → a i j ≠ 0) (m : GL (Fin n) K)
    (H1 : ∀ x : GL (Fin n) O, bc r x ∈ unipSym k n ρ κ → ∃ x' : GL (Fin n) O,
      bc O.subtype x' = m * bc O.subtype x * m⁻¹ ∧ ψ (edgeVal ρ κ a (bc r x')) = ψ (edgeVal ρ κ a (bc r x)))
    (H2 : ∀ x : GL (Fin n) O, bc r x ∈ unipSym k n ρ κ → ∃ x' : GL (Fin n) O,
      bc O.subtype x' = m⁻¹ * bc O.subtype x * m) : IsScal O m := by
  have hmax : RingHom.ker r = IsLocalRing.maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective r hr)
  have hunit : ∀ t : O, r t ≠ 0 → IsUnit t := fun t ht => by
    by_contra hc
    have h2 := (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hc)
    rw [← hmax, RingHom.mem_ker] at h2
    exact ht h2
  have inj : ∀ A B : Matrix (Fin n) (Fin n) O, A.map O.subtype = B.map O.subtype → A = B :=
    fun A B h => Matrix.map_injective O.subtype_injective h
  set mm := (m : Matrix (Fin n) (Fin n) K) with hmm
  set mi := ((m⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) with hmi
  haveI : NeZero n := ⟨by omega⟩
  have hm0 : mm ≠ 0 := fun h => by
    have := m.mul_inv
    rw [← hmm, h, zero_mul] at this
    exact zero_ne_one this
  obtain ⟨c₁, hc₁, i₁, j₁, h₁⟩ := exists_normalise O mm hm0
  set M₁ : Matrix (Fin n) (Fin n) K := (c₁ : K)⁻¹ • mm with hM₁
  set P₁ : Matrix (Fin n) (Fin n) K := (c₁ : K) • mi with hP₁
  have hc : (c₁ : K)⁻¹ * c₁ = 1 := inv_mul_cancel₀ c₁.ne_zero
  have hc' : (c₁ : K) * (c₁ : K)⁻¹ = 1 := mul_inv_cancel₀ c₁.ne_zero
  have hMP : M₁ * P₁ = 1 := by
    rw [hM₁, hP₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]; exact m.mul_inv
  have hPM : P₁ * M₁ = 1 := by
    rw [hM₁, hP₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', one_smul]; exact m.inv_mul
  have hconj : ∀ X, mm * X * mi = M₁ * X * P₁ := fun X => by
    rw [hM₁, hP₁, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul]
  have hconj' : ∀ X, mi * X * mm = P₁ * X * M₁ := fun X => by
    rw [hM₁, hP₁, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', one_smul]
  have e1 : ∀ i j, M₁ i j ∈ O := fun i j => by
    rw [hM₁, Matrix.smul_apply, smul_eq_mul]; exact hc₁ i j
  have hP0 : P₁ ≠ 0 := fun h => by
    rw [h, zero_mul] at hPM
    exact zero_ne_one hPM
  obtain ⟨c₂, hc₂, i₂, j₂, h₂⟩ := exists_normalise O P₁ hP0
  let m₁ : GL (Fin n) K := ⟨M₁, P₁, hMP, hPM⟩
  by_cases hc2O : (c₂ : K) ∈ O
  · have e2 : ∀ i j, P₁ i j ∈ O := fun i j => by
      have : P₁ i j = c₂ * ((c₂ : K)⁻¹ * P₁ i j) := by rw [← mul_assoc, mul_inv_cancel₀ c₂.ne_zero, one_mul]
      rw [this]; exact mul_mem hc2O (hc₂ i j)
    obtain ⟨x, hx⟩ := gl_of_int O m₁ e1 e2
    refine ⟨c₁, x, ?_⟩
    rw [hx]
    show mm = (c₁ : K) • ((c₁ : K)⁻¹ • mm)
    rw [smul_smul, hc', one_smul]
  exfalso

  set π : K := (c₂ : K)⁻¹ with hπdef
  have hπO : π ∈ O := (O.mem_or_inv_mem c₂).resolve_left hc2O
  set πo : O := ⟨π, hπO⟩ with hπo
  have hπ0 : πo ≠ 0 := fun h => inv_ne_zero c₂.ne_zero (congrArg Subtype.val h)
  have hπr : r πo = 0 := by
    by_contra h
    obtain ⟨u, hu⟩ := hunit _ h
    apply hc2O
    have h3 : (((u⁻¹ : Oˣ) : O) : K) * π = 1 := by
      have := congrArg Subtype.val u.inv_mul
      rw [hu] at this
      exact this
    have h4 : (((u⁻¹ : Oˣ) : O) : K) = c₂ := (mul_inv_eq_one₀ c₂.ne_zero).1 h3
    rw [← h4]; exact ((u⁻¹ : Oˣ) : O).2
  have e3 : ∀ i j, π * P₁ i j ∈ O := hc₂
  set Mo : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨M₁ i j, e1 i j⟩ with hMo
  set No : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨π * P₁ i j, e3 i j⟩ with hNo
  have hMoK : Mo.map O.subtype = M₁ := Matrix.ext fun _ _ => rfl
  have hNoK : No.map O.subtype = π • P₁ := Matrix.ext fun _ _ => rfl
  have hsc : ∀ (t : O) (A : Matrix (Fin n) (Fin n) O), (t • A).map O.subtype = (t : K) • A.map O.subtype :=
    fun t A => Matrix.ext fun _ _ => rfl
  have h1K : (1 : Matrix (Fin n) (Fin n) O).map O.subtype = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have hMN : Mo * No = πo • 1 := inj _ _ (by rw [Matrix.map_mul, hMoK, hNoK, hsc, h1K, Matrix.mul_smul, hMP])
  have hNM : No * Mo = πo • 1 := inj _ _ (by rw [Matrix.map_mul, hMoK, hNoK, hsc, h1K, Matrix.smul_mul, hPM])
  have hMo1 : Mo i₁ j₁ = 1 := Subtype.ext h₁
  have hNo1 : No i₂ j₂ = 1 := Subtype.ext h₂
  have hsingK : ∀ (i j : Fin n) (t : O), (Matrix.single i j t).map O.subtype = Matrix.single i j (t : K) :=
    fun i j t => by
      ext p q
      rw [Matrix.map_apply, Matrix.single_apply, Matrix.single_apply]
      split_ifs <;> simp
  have hconjO : ∀ x x' : GL (Fin n) O, bc O.subtype x' = m * bc O.subtype x * m⁻¹ →
      (x' : Matrix (Fin n) (Fin n) O).map O.subtype = M₁ * (x : Matrix (Fin n) (Fin n) O).map O.subtype * P₁ :=
    fun x x' h => by
      have := congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K)) h
      simp only [Units.val_mul] at this
      rw [← hconj]; exact this
  have hred1 : ∀ (x : GL (Fin n) O) (Y : Matrix (Fin n) (Fin n) O), (x : Matrix (Fin n) (Fin n) O) = 1 + Y →
      (∀ i j, r (Y i j) = 0) → bc r x = 1 := fun x Y hx hY => Units.ext (by
    show (x : Matrix (Fin n) (Fin n) O).map r = 1
    rw [hx]; ext i j
    by_cases h : i = j
    · subst h; simp [hY]
    · simp [Matrix.one_apply_ne h, hY])
  have hsingr : ∀ (i j : Fin n) (t : O), r t = 0 → ∀ p q, r (Matrix.single i j t p q) = 0 := fun i j t ht p q => by
    rw [Matrix.single_apply]; split_ifs <;> simp [ht]

  have hπdiv : ∀ t : O, r t = 0 → ∃ s, t = πo * s := fun t ht => by
    obtain ⟨x, hx⟩ := one_add_unit O r hr (Matrix.single j₁ i₂ t) (hsingr _ _ _ ht)
    obtain ⟨x', hx', -⟩ := H1 x (hred1 x _ hx (hsingr _ _ _ ht) ▸ Subgroup.one_mem _)
    have h5 := congrFun (congrFun (hconjO x x' hx') i₁) j₂
    rw [hx, Matrix.map_add _ (map_add _), h1K, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hMP, Matrix.add_apply, hsingK,
      mul_single_mul_apply, ← h1K] at h5
    have hP : P₁ i₂ j₂ = c₂ := ((inv_mul_eq_one₀ c₂.ne_zero).1 h₂).symm
    have hM : M₁ i₁ j₁ = 1 := h₁
    rw [hP, hM, one_mul] at h5
    have hmem : (t : K) * c₂ ∈ O := by
      have : (t : K) * c₂ = ((x' : Matrix (Fin n) (Fin n) O) i₁ j₂ : K) - ((1 : Matrix (Fin n) (Fin n) O) i₁ j₂ : K) := by
        have h5' : (((x' : Matrix (Fin n) (Fin n) O) i₁ j₂ : O) : K) = ((1 : Matrix (Fin n) (Fin n) O) i₁ j₂ : K) + t * c₂ := h5
        rw [h5']; ring
      rw [this]; exact sub_mem (Subtype.mem _) (Subtype.mem _)
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    show (t : K) = π * ((t : K) * c₂)
    rw [hπdef, mul_comm, mul_assoc, mul_inv_cancel₀ c₂.ne_zero, mul_one]

  set Mb := Mo.map r with hMb
  set Nb := No.map r with hNb

  set T : Fin n → Fin n → k := fun a' b' =>
    ∑ i, ∑ j, if symEdge ρ κ i j then a i j * (r (Mo i a') * r (No b' j)) else 0 with hT
  have hT0 : ∀ a' b', T a' b' = 0 := fun a' b' => by
    have key : ∀ s : O, ψ (r s * T a' b') = 1 := fun s => by
      have hsr : r (s * πo) = 0 := by rw [map_mul, hπr, mul_zero]
      obtain ⟨x, hx⟩ := one_add_unit O r hr (Matrix.single a' b' (s * πo)) (hsingr _ _ _ hsr)
      have hxr := hred1 x _ hx (hsingr _ _ _ hsr)
      obtain ⟨x', hx', hψx⟩ := H1 x (hxr ▸ Subgroup.one_mem _)
      have hx'e : ∀ i j, (x' : Matrix (Fin n) (Fin n) O) i j = (1 : Matrix (Fin n) (Fin n) O) i j + s * (Mo i a' * No b' j) :=
        fun i j => by
          apply Subtype.ext
          have h5 := congrFun (congrFun (hconjO x x' hx') i) j
          rw [hx, Matrix.map_add _ (map_add _), h1K, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hMP, Matrix.add_apply,
            hsingK, mul_single_mul_apply, ← h1K] at h5
          have h5' : (((x' : Matrix (Fin n) (Fin n) O) i j : O) : K) =
            ((1 : Matrix (Fin n) (Fin n) O) i j : K) + M₁ i a' * ((s : K) * π) * P₁ b' j := h5
          rw [h5']
          show _ = ((1 : Matrix (Fin n) (Fin n) O) i j : K) + (s : K) * (M₁ i a' * (π * P₁ b' j))
          ring
      have hev : edgeVal ρ κ a (bc r x') = r s * T a' b' := by
        unfold edgeVal
        rw [hT, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with he
        · have hij : i ≠ j := fun e => by unfold symEdge at he; rw [e] at he; omega
          show a i j * r ((x' : Matrix (Fin n) (Fin n) O) i j) = _
          rw [hx'e, Matrix.one_apply_ne hij]
          simp only [map_add, map_mul, map_zero, zero_add]
          ring
        · rw [mul_zero]
      rw [← hev, hψx, hxr, edgeVal_one, AddChar.map_zero_eq_one]
    by_contra h0
    apply hψ
    ext y
    obtain ⟨s, hs⟩ := hr (y / T a' b')
    rw [AddChar.one_apply, ← key s, hs, div_mul_cancel₀ _ h0]

  have hEst : ∀ i j : Fin n, i < j → ¬(ρ ≤ i.val ∧ i.val < ρ + κ ∧ j.val = ρ + κ) →
      ∃ y : Matrix (Fin n) (Fin n) O, Mo * y = (1 + Matrix.single i j 1) * Mo := fun i j hij hal => by
    have hij' : i.val < j.val := hij
    have hne : j ≠ i := ne_of_gt hij
    have hEE : Matrix.single i j (1 : O) * Matrix.single i j 1 = 0 := Matrix.single_mul_single_of_ne 1 i j i hne 1
    let x : GL (Fin n) O := ⟨1 + Matrix.single i j 1, 1 - Matrix.single i j 1,
      by rw [add_mul, one_mul, mul_sub, mul_one, hEE, sub_zero, sub_add_cancel],
      by rw [sub_mul, one_mul, mul_add, mul_one, hEE, add_zero, add_sub_cancel_right]⟩
    have hxe : ∀ p q, ((bc r x : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) p q =
        r ((1 : Matrix (Fin n) (Fin n) O) p q) + (if i = p ∧ j = q then 1 else 0) := fun p q => by
      show r ((1 + Matrix.single i j (1 : O)) p q) = _
      rw [Matrix.add_apply, map_add, Matrix.single_apply]
      split_ifs <;> simp
    have hxu : bc r x ∈ unipSym k n ρ κ := by
      refine mem_unipSym_of _ (fun p q hpq => ?_) (fun p => ?_) (fun p q h1 h2 h3 => ?_)
      · have hpq' : p ≠ q := fun e => by rw [e] at hpq; omega
        rw [hxe, Matrix.one_apply_ne hpq', map_zero, zero_add, if_neg]
        rintro ⟨rfl, rfl⟩; omega
      · rw [hxe, Matrix.one_apply_eq, map_one, if_neg, add_zero]
        rintro ⟨rfl, e⟩; exact hne e
      · have hpq' : p ≠ q := fun e => by rw [e] at h2; omega
        rw [hxe, Matrix.one_apply_ne hpq', map_zero, zero_add, if_neg]
        rintro ⟨rfl, rfl⟩; exact hal ⟨h1, h2, h3⟩
    obtain ⟨y, hy⟩ := H2 x hxu
    refine ⟨y, inj _ _ ?_⟩
    have h5 := congrArg (fun g : GL (Fin n) K => (g : Matrix (Fin n) (Fin n) K)) hy
    simp only [Units.val_mul] at h5
    have h6 : (y : Matrix (Fin n) (Fin n) O).map O.subtype = P₁ * (x : Matrix (Fin n) (Fin n) O).map O.subtype * M₁ := by
      rw [← hconj']; exact h5
    rw [Matrix.map_mul, Matrix.map_mul, hMoK, h6, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMP, Matrix.one_mul]

  have hNbMb : Nb * Mb = 0 := by
    rw [hNb, hMb, ← Matrix.map_mul, hNM]
    ext i j
    simp [hπr]
  set A' : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => if symEdge ρ κ i j then a i j else 0 with hA'
  have hz : ∀ w : Fin n → k, (fun j => ∑ i, if symEdge ρ κ i j then a i j * w i else 0) = A'ᵀ *ᵥ w := fun w => by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hA', Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hNAM : Nb * A'ᵀ * Mb = 0 := by
    ext b' l
    rw [Matrix.zero_apply, ← hT0 l b']
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hA', Matrix.of_apply, Finset.sum_mul, hT, hMb, hNb, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  set V := LinearMap.range (Matrix.mulVecLin Mb) with hV
  have hV0 : V ≠ ⊥ := by
    intro h
    have h1 : Mb *ᵥ Pi.single j₁ 1 ∈ V := ⟨_, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    have h2 := congrFun h1 i₁
    rw [Matrix.mulVec_single_one] at h2
    simp [hMb, hMo1] at h2
  have hAst : ∀ w ∈ V, (fun j => ∑ i, if symEdge ρ κ i j then a i j * w i else 0) ∈ V := by
    rintro w ⟨u, rfl⟩
    rw [hz]
    obtain ⟨u', hu'⟩ := GlobalTheory.T.ker_reduction_le_range_reduction_of_mul_eq_smul r hr Mo No πo hπ0 hπdiv hMN (A'ᵀ *ᵥ (Mb *ᵥ u)) (by
      rw [← hNb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNAM, Matrix.zero_mulVec])
    exact ⟨u', hu'.symm⟩
  have hEst' : ∀ i j : Fin n, i < j → ¬(ρ ≤ i.val ∧ i.val < ρ + κ ∧ j.val = ρ + κ) → ∀ w ∈ V, Pi.single i (w j) ∈ V := by
    rintro i j hij hal w ⟨u, rfl⟩
    obtain ⟨y, hy⟩ := hEst i j hij hal
    have hs1 : (Matrix.single i j (1 : O)).map r = Matrix.single i j 1 := by
      ext p q
      rw [Matrix.map_apply, Matrix.single_apply, Matrix.single_apply]
      split_ifs <;> simp
    have hyb : Mb * y.map r = (1 + Matrix.single i j 1) * Mb := by
      rw [hMb, ← Matrix.map_mul, hy, Matrix.map_mul, Matrix.map_add _ (map_add _), hs1, Matrix.map_one _ (map_zero _) (map_one _)]
    refine ⟨(y.map r - 1) *ᵥ u, ?_⟩
    show Mb *ᵥ ((y.map r - 1) *ᵥ u) = Pi.single i ((Mb *ᵥ u) j)
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, hyb, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, add_sub_cancel_left,
      ← Matrix.mulVec_mulVec]
    ext p
    by_cases h : p = i
    · subst h; simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
    · rw [Pi.single_eq_of_ne h]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.single_apply, if_neg (fun e => h e.1.symm), zero_mul]
  have htop := GlobalTheory.T.symEdge_stable_submodule_eq_top k n ρ κ hn hρ a ha V hV0 hAst hEst'
  have hmemv : Pi.single j₂ (1 : k) ∈ V := htop ▸ Submodule.mem_top
  obtain ⟨u, hu⟩ := hmemv
  have h6 : Nb *ᵥ Pi.single j₂ 1 = 0 := by
    rw [← hu]
    show Nb *ᵥ (Mb *ᵥ u) = 0
    rw [Matrix.mulVec_mulVec, hNbMb, Matrix.zero_mulVec]
  have h7 := congrFun h6 i₂
  rw [Matrix.mulVec_single_one] at h7
  simp [hNb, hNo1] at h7
end GlobalTheory.ScalInt
