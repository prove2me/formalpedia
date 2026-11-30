-- Prove2me | solution 1 for GlobalTheory.MultOneRealised.exists_rep_of_mult_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:01:47.593513+00:00
-- url     : https://prove2.me/submissions/6fd0ba08-9201-424a-818f-0bd532834944

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_c7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharTraceMulIdempotent
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_AsAlgebraHomSurjectiveOfFinrankIntertwiningMapEq
import Definitions.hex_dd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingCharacterEqFinrankInte
import Definitions.hex_0a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingSelfIrreducibleAlgClos
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepRealisingCharOfMultiplicityOne
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_80.Thm_GlobalTheory_BI_isChar_trace_mul_idempotent
import Theorems.hex_6b.hex_6d.Thm_GlobalTheory_BI_pair_character_eq_finrank
import Theorems.hex_d1.hex_1e.Thm_GlobalTheory_BI_pair_self_of_isIrrChar_algClosed
import Theorems.hex_43.hex_b9.Thm_GlobalTheory_asAlgebraHom_surjective_of_finrank_intertwiningMap_eq_one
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


section
open GlobalTheory.FinGL Formalism.L2.DIV Module
noncomputable section
namespace GlobalTheory.MultOneRealised
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
open Module in
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G] in
private lemma natCast_smul_eq_trace_smul_one_of_commute {L G : Type} [Field L] [Group G] {n : ℕ}
    (ρ : Representation L G (Fin n → L)) (h1 : Module.finrank L (ρ.IntertwiningMap ρ) = 1)
    (T : Module.End L (Fin n → L)) (hT : ∀ g, T * ρ g = ρ g * T) :
    (n : L) • T = LinearMap.trace L _ T • 1 := by
  haveI : Nontrivial (ρ.IntertwiningMap ρ) := Module.nontrivial_of_finrank_eq_succ h1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : ρ.IntertwiningMap ρ) one_ne_zero).1 h1
    ⟨T, fun g => hT g⟩
  have hT' : T = c • 1 := by
    have := congrArg Representation.IntertwiningMap.toLinearMap hc
    rw [Representation.IntertwiningMap.toLinearMap_smul] at this
    have h' : c • (1 : Module.End L (Fin n → L)) = T := this
    exact h'.symm
  subst hT'
  simp [LinearMap.trace_one, mul_comm, smul_smul]
open Module in
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G] in
private lemma natCast_mul_sum_trace_conj_eq_mul_trace {L G : Type} [Field L] [Group G] [Fintype G] {n : ℕ}
    (ρ : Representation L G (Fin n → L)) (h1 : Module.finrank L (ρ.IntertwiningMap ρ) = 1)
    (a b : G) :
    (n : L) * ∑ x : G, LinearMap.trace L _ (ρ (a * (x * b * x⁻¹))) =
      Fintype.card G * LinearMap.trace L _ (ρ b) * LinearMap.trace L _ (ρ a) := by
  set T : Module.End L (Fin n → L) := ∑ x : G, ρ x * ρ b * ρ x⁻¹ with hTdef
  have hT : ∀ g, T * ρ g = ρ g * T := by
    intro g
    rw [hTdef, Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x => ?_
    simp only [Equiv.coe_mulLeft, ← map_mul, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have key := natCast_smul_eq_trace_smul_one_of_commute ρ h1 T hT
  have htr : LinearMap.trace L _ T = Fintype.card G * LinearMap.trace L _ (ρ b) := by
    have hx : ∀ x : G, LinearMap.trace L _ (ρ x * ρ b * ρ x⁻¹) = LinearMap.trace L _ (ρ b) := by
      intro x
      rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel, one_mul]
    rw [hTdef, map_sum]
    simp [hx]
  have := congrArg (fun S => LinearMap.trace L _ (ρ a * S)) key
  simp only [mul_smul_comm, map_smul, mul_one, smul_eq_mul] at this
  rw [htr] at this
  rw [← this, hTdef]
  simp only [Finset.mul_sum, map_sum, map_mul, mul_assoc]
open Module in
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G] in
private lemma trace_rep_conj_eq {L G : Type} [Field L] [Group G] {V : Type} [AddCommGroup V] [Module L V]
    (ρ : Representation L G V) (g y : G) :
    LinearMap.trace L V (ρ (g * y * g⁻¹)) = LinearMap.trace L V (ρ y) := by
  rw [map_mul ρ (g * y), map_mul ρ g, LinearMap.trace_mul_comm L (ρ g * ρ y) (ρ g⁻¹), ← mul_assoc,
    ← map_mul ρ g⁻¹ g, inv_mul_cancel, map_one, one_mul]
open Module in
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G] in
private lemma natCast_mul_sum_trace_inv_mul_trace_mul_eq {L G : Type} [Field L] [Group G] [Fintype G] {n : ℕ}
    (ρ : Representation L G (Fin n → L)) (h1 : Module.finrank L (ρ.IntertwiningMap ρ) = 1)
    (hpair : ∑ y : G, LinearMap.trace L _ (ρ y⁻¹) * LinearMap.trace L _ (ρ y) = Fintype.card G)
    (b : G) :
    (n : L) * ∑ y : G, LinearMap.trace L _ (ρ y⁻¹) * LinearMap.trace L _ (ρ (y * b)) =
      Fintype.card G * LinearMap.trace L _ (ρ b) := by
  set Z : Module.End L (Fin n → L) := ∑ y : G, LinearMap.trace L _ (ρ y⁻¹) • ρ y with hZdef
  have hZ : ∀ g, Z * ρ g = ρ g * Z := by
    intro g
    rw [hZdef, Finset.sum_mul, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv ((MulAut.conj g).toEquiv) _ _ fun y => ?_
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, mul_inv_rev,
      inv_inv, smul_mul_assoc, mul_smul_comm, ← map_mul]
    rw [← mul_assoc g, trace_rep_conj_eq, inv_mul_cancel_right]
  have key := natCast_smul_eq_trace_smul_one_of_commute ρ h1 Z hZ
  have htr : LinearMap.trace L _ Z = Fintype.card G := by
    rw [hZdef, map_sum, ← hpair]
    simp
  have := congrArg (fun S => LinearMap.trace L _ (S * ρ b)) key
  simp only [smul_mul_assoc, map_smul, one_mul, smul_eq_mul, htr] at this
  rw [← this, hZdef, Finset.sum_mul, map_sum]
  simp [map_mul, smul_mul_assoc]
open Module in
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G] in
private lemma trace_leftReg_mul_mulRight_eq_sum_coeff {K G : Type} [Field K] [Group G] [Fintype G]
    (f : MonoidAlgebra K G) (t : G) :
    LinearMap.trace K _ (_root_.GlobalTheory.MultOneRealised.leftReg K G t * LinearMap.mulRight K f) =
      ∑ x : G, f.coeff (x⁻¹ * t⁻¹ * x) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (MonoidAlgebra.basis G K), Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
  simp only [_root_.GlobalTheory.MultOneRealised.leftReg, MonoidHom.coe_mk, OneHom.coe_mk, Module.End.mul_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one]
  simp [MonoidAlgebra.basis, MonoidAlgebra.single_mul_apply, mul_assoc]
end GlobalTheory.MultOneRealised
end
end

set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
noncomputable section
open GlobalTheory GlobalTheory.MultOneRealised
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
open Module
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.MultOneRealised
namespace _root_.GlobalTheory.MultOneRealised
theorem _root_.solution : ∀ (K : Type) [Field K] [CharZero K] (G : Type) [Group G] [Fintype G] (χ : G → K), _root_.Formalism.L2.DIV.IsAbsIrrChar χ → ∀ (P : Subgroup G) [Fintype P] (ψ : P →* Kˣ), ∑ h : P, χ (h : G) * (((ψ h)⁻¹ : Kˣ) : K) = (Fintype.card P : K) → ∃ (n : ℕ) (τ : Representation K G (Fin n → K)), 0 < n ∧ Function.Surjective τ.asAlgebraHom ∧ ∀ g, LinearMap.trace K (Fin n → K) (τ g) = χ g := by
  intro K _ _ G _ _ χ hχ P _ ψ hsum
  classical
  obtain ⟨n₀, ρ, hirr, hch⟩ := hχ
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  have hch' : ∀ g, LinearMap.trace (AlgebraicClosure K) _ (ρ g) =
      algebraMap K (AlgebraicClosure K) (χ g) := hch
  have hirrc : _root_.GlobalTheory.BI.IsIrrChar (AlgebraicClosure K) (AlgebraicClosure K)
      (fun g => algebraMap K (AlgebraicClosure K) (χ g)) :=
    ⟨n₀, ρ, hirr, fun g => by rw [hch g]; rfl⟩
  have hp1 := _root_.GlobalTheory.BI.pair_self_of_isIrrChar_algClosed _ G _ hirrc
  have hp2 := _root_.GlobalTheory.BI.pair_character_eq_finrank (AlgebraicClosure K)
    (AlgebraicClosure K) G _ _ ρ ρ
  have hfun : (fun g => algebraMap (AlgebraicClosure K) (AlgebraicClosure K) (ρ.character g)) =
      fun g => algebraMap K (AlgebraicClosure K) (χ g) := by
    funext g; rw [hch g]; rfl
  rw [hfun, hp1] at hp2
  have h1 : Module.finrank (AlgebraicClosure K) (ρ.IntertwiningMap ρ) = 1 := by
    exact_mod_cast hp2.symm
  have hpair : ∑ y : G, LinearMap.trace (AlgebraicClosure K) _ (ρ y⁻¹) *
      LinearMap.trace (AlgebraicClosure K) _ (ρ y) = Fintype.card G := by
    have := hp1
    unfold _root_.GlobalTheory.BI.pair at this
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
      inv_mul_eq_one₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at this
    rw [this]
    exact Finset.sum_congr rfl fun y _ => by rw [hch', hch', mul_comm]
  have hn : algebraMap K (AlgebraicClosure K) (χ 1) = n₀ := by
    rw [← hch', map_one, LinearMap.trace_one, Module.finrank_fin_fun]
  have hAv : ∀ a b : G, (n₀ : AlgebraicClosure K) *
      ∑ x : G, algebraMap K (AlgebraicClosure K) (χ (a * (x * b * x⁻¹))) =
      Fintype.card G * algebraMap K (AlgebraicClosure K) (χ b) *
        algebraMap K (AlgebraicClosure K) (χ a) := by
    intro a b
    have := natCast_mul_sum_trace_conj_eq_mul_trace ρ h1 a b
    simpa only [hch'] using this
  have hO : ∀ b : G, (n₀ : AlgebraicClosure K) * ∑ y : G, algebraMap K (AlgebraicClosure K) (χ y⁻¹) *
      algebraMap K (AlgebraicClosure K) (χ (y * b)) =
      Fintype.card G * algebraMap K (AlgebraicClosure K) (χ b) := by
    intro b
    have := natCast_mul_sum_trace_inv_mul_trace_mul_eq ρ h1 hpair b
    simpa only [hch'] using this
  have hcl : ∀ g y : G, algebraMap K (AlgebraicClosure K) (χ (g * y * g⁻¹)) =
      algebraMap K (AlgebraicClosure K) (χ y) := by
    intro g y; rw [← hch', ← hch', trace_rep_conj_eq]
  have hn0 : (n₀ : AlgebraicClosure K) ≠ 0 := by
    obtain ⟨hnt, -⟩ := _root_.GlobalTheory.asAlgebraHom_surjective_of_finrank_intertwiningMap_eq_one _ G _ ρ h1
    rcases Nat.eq_zero_or_pos n₀ with h0 | h0
    · subst h0
      exact absurd hnt (not_nontrivial_iff_subsingleton.2 inferInstance)
    · exact Nat.cast_ne_zero.2 h0.ne'
  let c : G → K := fun g => χ 1 / (Fintype.card G * Fintype.card P) *
    ∑ h : P, (((ψ h)⁻¹ : Kˣ) : K) * χ (h * g⁻¹)
  let f : MonoidAlgebra K G := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm c)
  have hf : ∀ x, f.coeff x = c x := fun x => by simp [f]
  have hP : (Fintype.card P : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hG : (Fintype.card G : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set ι := algebraMap K (AlgebraicClosure K) with hι
  have hsum' : ∑ h : P, ι (χ h) * ι (((ψ h)⁻¹ : Kˣ) : K) = Fintype.card P := by
    have := congrArg ι hsum
    simpa only [map_sum, map_mul, map_natCast] using this
  have hψ : ∀ a b : P, ι (((ψ (a * b))⁻¹ : Kˣ) : K) =
      ι (((ψ a)⁻¹ : Kˣ) : K) * ι (((ψ b)⁻¹ : Kˣ) : K) := by
    intro a b; rw [map_mul, mul_inv, Units.val_mul, map_mul]
  have hcyc : ∀ a b : G, ι (χ (a * b)) = ι (χ (b * a)) := by
    intro a b; rw [← hcl a (b * a)]; congr 2; group
  have hidem : f * f = f := by
    refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
    rw [MonoidAlgebra.mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
    simp only [hf]
    apply ι.injective
    have hinner : ∀ h k : G, ∑ y : G, ι (χ (h * y⁻¹)) * ι (χ (k * (y⁻¹ * g)⁻¹)) =
        Fintype.card G * ι (χ (h * k * g⁻¹)) / n₀ := by
      intro h k
      rw [eq_div_iff hn0, ← hO (h * k * g⁻¹), mul_comm]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun y => ?_
      simp only [Equiv.coe_mulRight]
      rw [show k * (y⁻¹ * g)⁻¹ = k * g⁻¹ * y by group, hcyc (k * g⁻¹) y,
        show (y * h⁻¹)⁻¹ = h * y⁻¹ by group, show y * h⁻¹ * (h * k * g⁻¹) = y * (k * g⁻¹) by group]
    simp only [c, map_sum, map_mul, map_div₀, map_natCast, hn]
    set A : AlgebraicClosure K := (n₀ : AlgebraicClosure K) / (Fintype.card G * Fintype.card P) with hA
    calc ∑ y : G, (A * ∑ h : P, ι (((ψ h)⁻¹ : Kˣ) : K) * ι (χ (h * y⁻¹))) *
          (A * ∑ k : P, ι (((ψ k)⁻¹ : Kˣ) : K) * ι (χ (k * (y⁻¹ * g)⁻¹)))
        = ∑ y : G, ∑ h : P, ∑ k : P, A * A * (ι (((ψ h)⁻¹ : Kˣ) : K) * ι (((ψ k)⁻¹ : Kˣ) : K)) *
            (ι (χ (h * y⁻¹)) * ι (χ (k * (y⁻¹ * g)⁻¹))) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ h : P, ∑ k : P, A * A * (ι (((ψ h)⁻¹ : Kˣ) : K) * ι (((ψ k)⁻¹ : Kˣ) : K)) *
            (Fintype.card G * ι (χ (h * k * g⁻¹)) / n₀) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, hinner]
      _ = ∑ h : P, ∑ m : P, A * A * ι (((ψ m)⁻¹ : Kˣ) : K) *
            (Fintype.card G * ι (χ (m * g⁻¹)) / n₀) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun k => ?_
          simp only [Equiv.coe_mulLeft, hψ, Subgroup.coe_mul, mul_assoc]
      _ = A * ∑ m : P, ι (((ψ m)⁻¹ : Kˣ) : K) * ι (χ (m * g⁻¹)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hA]
          field_simp
  have hI2 : ∀ t : G, ∑ x : G, c (x⁻¹ * t⁻¹ * x) = χ t := by
    intro t
    apply ι.injective
    have hx : ∀ h : G, ∑ x : G, ι (χ (h * (x⁻¹ * t⁻¹ * x)⁻¹)) =
        Fintype.card G * ι (χ t) * ι (χ h) / n₀ := by
      intro h
      rw [eq_div_iff hn0, ← hAv h t, mul_comm]
      congr 1
      exact Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by simp [mul_assoc]
    simp only [c, map_sum, map_mul, map_div₀, map_natCast, hn]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hx]
    calc (n₀ : AlgebraicClosure K) / (Fintype.card G * Fintype.card P) *
          ∑ h : P, ι (((ψ h)⁻¹ : Kˣ) : K) * (Fintype.card G * ι (χ t) * ι (χ h) / n₀)
        = (n₀ : AlgebraicClosure K) / (Fintype.card G * Fintype.card P) *
          (Fintype.card G * ι (χ t) / n₀ * ∑ h : P, ι (χ h) * ι (((ψ h)⁻¹ : Kˣ) : K)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ => by ring
      _ = ι (χ t) := by
          rw [hsum']
          field_simp
  let e : Module.End K (MonoidAlgebra K G) := LinearMap.mulRight K f
  have he : e * e = e := by
    refine LinearMap.ext fun x => ?_
    simp [e, mul_assoc, hidem]
  have hcomm : ∀ t, _root_.GlobalTheory.MultOneRealised.leftReg K G t * e = e * _root_.GlobalTheory.MultOneRealised.leftReg K G t := by
    intro t
    refine LinearMap.ext fun x => ?_
    simp [e, _root_.GlobalTheory.MultOneRealised.leftReg, mul_assoc]
  obtain ⟨n, τ, hτ⟩ := _root_.GlobalTheory.BI.isChar_trace_mul_idempotent K G _ (_root_.GlobalTheory.MultOneRealised.leftReg K G) e he hcomm
  have htr : ∀ g, LinearMap.trace K (Fin n → K) (τ g) = χ g := by
    intro g
    have := hτ g
    dsimp only [e] at this
    rw [trace_leftReg_mul_mulRight_eq_sum_coeff] at this
    simp only [hf, hI2, Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  have hτ1 : Module.finrank K (τ.IntertwiningMap τ) = 1 := by
    have hq := _root_.GlobalTheory.BI.pair_character_eq_finrank K (AlgebraicClosure K)
      G _ _ τ τ
    have hfun' : (fun g => algebraMap K (AlgebraicClosure K) (τ.character g)) =
        fun g => algebraMap K (AlgebraicClosure K) (χ g) := by
      funext g; rw [show τ.character g = χ g from htr g]
    rw [hfun', hp1] at hq
    exact_mod_cast hq.symm
  obtain ⟨hnt, hsurj⟩ := _root_.GlobalTheory.asAlgebraHom_surjective_of_finrank_intertwiningMap_eq_one K G _ τ hτ1
  refine ⟨n, τ, ?_, hsurj, htr⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact absurd hnt (not_nontrivial_iff_subsingleton.2 inferInstance)
  · exact h0
end _root_.GlobalTheory.MultOneRealised
end GlobalTheory.MultOneRealised
