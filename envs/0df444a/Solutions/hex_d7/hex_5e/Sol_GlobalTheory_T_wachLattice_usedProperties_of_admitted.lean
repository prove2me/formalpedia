-- Prove2me | solution 1 for GlobalTheory.T.wachLattice_usedProperties_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:11:58.333865+00:00
-- url     : https://prove2.me/submissions/696fd691-deab-4938-bffd-3dc54c9c3840

import Mathlib
import Definitions.hex_49.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeUsedPropertiesOfAdmitted
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_06.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeUsedPropertiesOfAdmittedStatement
import Theorems.hex_70.hex_54.Thm_GlobalTheory_Cmp_JumpDict_filV_sep
import Theorems.hex_ce.hex_f6.Thm_GlobalTheory_DeRhamSplit_mul_mem_DdR
import Theorems.hex_18.hex_3c.Thm_GlobalTheory_ExpImage_EmbFil_emb_mem_fil_zero
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_8c.hex_59.Thm_GlobalTheory_NL_CompD_act_FilV
import Theorems.hex_e3.hex_37.Thm_GlobalTheory_NL_CompD_act_compKer
import Theorems.hex_4c.hex_5b.Thm_GlobalTheory_NL_CompD_coords_ker
import Theorems.hex_be.hex_68.Thm_GlobalTheory_NL_CompD_coords_mu
import Theorems.hex_9d.hex_a9.Thm_GlobalTheory_NL_CompD_coords_smul
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_NL_CompD_coords_surj
import Theorems.hex_d7.hex_0c.Thm_GlobalTheory_NL_CompD_exists_conj
import Theorems.hex_07.hex_d4.Thm_GlobalTheory_NL_CompD_exists_factor
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_NL_CompD_exists_lift
import Theorems.hex_ca.hex_0d.Thm_GlobalTheory_NL_CompD_exists_part
import Theorems.hex_83.hex_26.Thm_GlobalTheory_NL_CompD_exists_proj
import Theorems.hex_e3.hex_88.Thm_GlobalTheory_NL_CompD_exists_sum
import Theorems.hex_92.hex_c1.Thm_GlobalTheory_NL_CompD_filAt_iff
import Theorems.hex_ff.hex_55.Thm_GlobalTheory_NL_CompD_finite_DcrisL
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_NL_CompD_indep_of_span
import Theorems.hex_21.hex_6b.Thm_GlobalTheory_NL_CompD_iota_mem
import Theorems.hex_e6.hex_ae.Thm_GlobalTheory_NL_CompD_iota_mu
import Theorems.hex_c1.hex_95.Thm_GlobalTheory_NL_CompD_mem_DcrisL
import Theorems.hex_32.hex_72.Thm_GlobalTheory_NL_CompD_mem_DdR
import Theorems.hex_0c.hex_5d.Thm_GlobalTheory_NL_CompD_mem_DdRE
import Theorems.hex_82.hex_bf.Thm_GlobalTheory_NL_CompD_muHom_apply
import Theorems.hex_ee.hex_a3.Thm_GlobalTheory_NL_CompD_mu_FilV
import Theorems.hex_bd.hex_b1.Thm_GlobalTheory_NL_CompD_mu_mem_Dcris
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_NL_CompD_mu_mem_others
import Theorems.hex_6e.hex_99.Thm_GlobalTheory_NL_CompD_mu_mu
import Theorems.hex_36.hex_56.Thm_GlobalTheory_NL_CompD_mu_one
import Theorems.hex_49.hex_ce.Thm_GlobalTheory_NL_CompD_mu_sub
import Theorems.hex_96.hex_1b.Thm_GlobalTheory_NL_CompD_om_mul_mem_Fil
import Theorems.hex_24.hex_8f.Thm_GlobalTheory_NL_CompD_others_le_compKer
import Theorems.hex_1a.hex_67.Thm_GlobalTheory_NL_EvdR_exists_ev_dR
import Theorems.hex_42.hex_2f.Thm_GlobalTheory_NL_FullLevel_full_of_span
import Theorems.hex_65.hex_31.Thm_GlobalTheory_NL_GradedLat_graded_of_level_le
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_c7.hex_c4.Thm_GlobalTheory_NL_LatFil_conv_mem
import Theorems.hex_90.hex_91.Thm_GlobalTheory_NL_LatFil_conv_one
import Theorems.hex_98.hex_3a.Thm_GlobalTheory_NL_LatFil_crd_compKer
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_NL_LatFil_crd_filV
import Theorems.hex_12.hex_a3.Thm_GlobalTheory_NL_LatFil_crd_mulVR
import Theorems.hex_b6.hex_f0.Thm_GlobalTheory_NL_LatFil_crd_smul
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_NL_LatFil_crd_sum_tmul
import Theorems.hex_f7.hex_1f.Thm_GlobalTheory_NL_LatFil_crd_sup
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_NL_LatFil_finrank_le
import Theorems.hex_36.hex_3d.Thm_GlobalTheory_NL_LatFil_mem_sup_iff
import Theorems.hex_91.hex_ab.Thm_GlobalTheory_NL_LatFil_single_mem_iff
import Theorems.hex_92.hex_ab.Thm_GlobalTheory_NL_LatFil_sum_tmul_mem_filV
import Theorems.hex_cb.hex_b0.Thm_GlobalTheory_NL_LevInj_card_emb
import Theorems.hex_cb.hex_90.Thm_GlobalTheory_NL_LevInj_card_eq_rank
import Theorems.hex_ad.hex_56.Thm_GlobalTheory_NL_LevInj_coeff_smul_hahn
import Theorems.hex_39.hex_af.Thm_GlobalTheory_NL_LevInj_conv_C
import Theorems.hex_0c.hex_7e.Thm_GlobalTheory_NL_LevInj_conv_X_pow
import Theorems.hex_7d.hex_8c.Thm_GlobalTheory_NL_LevInj_conv_single
import Theorems.hex_58.hex_29.Thm_GlobalTheory_NL_LevInj_indep_of_span
import Theorems.hex_f7.hex_92.Thm_GlobalTheory_NL_LevInj_lift_smul
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_NL_LevInj_rank_le
import Theorems.hex_9a.hex_3a.Thm_GlobalTheory_NL_N_basis
import Theorems.hex_54.hex_ba.Thm_GlobalTheory_NL_PerS_core
import Theorems.hex_a4.hex_14.Thm_GlobalTheory_NL_Points_points
import Theorems.hex_36.hex_39.Thm_GlobalTheory_NL_SandArb_sandwich
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_28.hex_ab.Thm_GlobalTheory_Per_DeRhamSpan_tied_deRham_span
import Theorems.hex_15.hex_c6.Thm_GlobalTheory_Per_FilCount_filV_antitone
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_Per_FilCount_filV_exhaustive
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_Per_FilLetUnram_toDR_FilLet
import Theorems.hex_65.hex_94.Thm_GlobalTheory_Per_LetterDim_finite_Dcris
import Theorems.hex_c1.hex_e6.Thm_GlobalTheory_Per_LetterDim_tied_letter_component_finrank
import Theorems.hex_f6.hex_87.Thm_GlobalTheory_Per_Sen_adapted_basis_jumps
import Theorems.hex_56.hex_59.Thm_GlobalTheory_RegularRing_isField_of_tied
import Theorems.hex_56.hex_8d.Thm_GlobalTheory_SenLines_coords_of_lines
import Theorems.hex_4a.hex_48.Thm_GlobalTheory_SenLines_exists_qFrame
import Theorems.hex_3f.hex_d3.Thm_GlobalTheory_SenLines_exists_theta
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_SenLines_finrank_lattice
import Theorems.hex_28.hex_9b.Thm_GlobalTheory_SenLines_senPair
import Theorems.hex_f0.hex_84.Thm_GlobalTheory_SenLines_theta_mem
import Theorems.hex_9a.hex_58.Thm_GlobalTheory_SenOperator_aeval_eq_zero_of_diagWith
import Theorems.hex_15.hex_5d.Thm_GlobalTheory_SenOperator_aeval_intertwine
import Theorems.hex_90.hex_e8.Thm_GlobalTheory_SenOperator_charpoly_of_integral
import Theorems.hex_5a.hex_3c.Thm_GlobalTheory_SenOperator_exists_basis_quot
import Theorems.hex_8f.hex_8f.Thm_GlobalTheory_SenOperator_exists_glue
import Theorems.hex_d0.hex_c5.Thm_GlobalTheory_SenOperator_exists_of_mem_qN
import Theorems.hex_30.hex_3b.Thm_GlobalTheory_SenOperator_pr_apply
import Theorems.hex_03.hex_a6.Thm_GlobalTheory_SenOperator_spanIsLines_of_coeff
import Theorems.hex_c8.hex_f2.Thm_GlobalTheory_T_map_Dcris_eq_DdR_crystalline_unramified
import Theorems.hex_50.hex_5a.Thm_GlobalTheory_WachFree_wach_free
import Theorems.hex_3c.hex_40.Thm_GlobalTheory_WachQN_heights_of_admitted
import Theorems.hex_99.hex_1c.Thm_GlobalTheory_WachQN_invBasis_of_admitted
import Theorems.hex_95.hex_ff.Thm_GlobalTheory_WachQN_saturated_caseA
import Theorems.hex_1f.hex_85.Thm_GlobalTheory_WachRankOne_rankOne_of_senOp
import Theorems.hex_3e.hex_8e.Thm_GlobalTheory_WachTie_exists_invariant_basis
import Theorems.hex_27.hex_4d.Thm_GlobalTheory_WachUse_additive_of_caseA
import Theorems.hex_bc.hex_0f.Thm_GlobalTheory_exists_isPt_primitiveRoot
import Theorems.hex_68.hex_82.Thm_P2M_GlobalTheory_SenLines_tie___e2399f0122a5
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Period
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
theorem mu_iota_mem [FiniteDimensional Qp K] [FiniteDimensional Qp K₀]
    (hc : Fintype.card (K →ₐ[Qp] LL) = finrank Qp K) (hc0 : Fintype.card (K₀ →ₐ[Qp] LL) = finrank Qp K₀)
    (τ : K →ₐ[Qp] LL) (k : K) (d : T.V ⊗[Qp] B) (hd : d ∈ Dcris PD T.ρ) :
    mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) d) ∈
      (DcrisL PD T.ρ (τ.comp (IsScalarTower.toAlgHom Qp K₀ K))).map (ιV PD (LL := LL) (V := T.V)) ⊔
        others PD T τ := by
  obtain ⟨y, h1, h2⟩ := exists_sum hc0 _ (mu_mem_Dcris PD T) d hd
  rw [← h1, map_sum, map_sum]
  refine Submodule.sum_mem _ fun σ _ => ?_
  let N : Submodule LL (T.V ⊗[Qp] BdR) := DdR PD T.ρ ⊓ ⨅ c : K₀,
    LinearMap.ker (mu Qp LL T.V (algebraMap K BdR (algebraMap K₀ K c)) - σ c • LinearMap.id)
  have hN : ∀ x, x ∈ N ↔ x ∈ DdR PD T.ρ ∧
      ∀ c, mu Qp LL T.V (algebraMap K BdR (algebraMap K₀ K c)) x = σ c • x := by
    simp [N, Submodule.mem_iInf, sub_eq_zero]
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_part PD T hc τ N inf_le_left (fun c x hx => by
      rw [hN] at hx ⊢
      refine ⟨GlobalTheory.DeRhamSplit.mul_mem_DdR PD T.ρ c x hx.1, fun c' => ?_⟩
      rw [mu_mu, mul_comm, ← mu_mu, hx.2, map_smul])
    (ιV PD (LL := LL) (V := T.V) (y σ)) (by
      rw [hN]
      exact ⟨iota_mem PD T _ (h2 σ).1, fun c => by rw [← iota_mu, (h2 σ).2, map_smul]⟩)
  by_cases hσ : σ = τ.comp (IsScalarTower.toAlgHom Qp K₀ K)
  · have e : mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) (y σ)) =
        τ k • ιV PD (LL := LL) (V := T.V) (y σ) +
          (mu Qp LL T.V (algebraMap K BdR k) (ιV PD (LL := LL) (V := T.V) (y σ) - z) -
            τ k • (ιV PD (LL := LL) (V := T.V) (y σ) - z)) := by
      rw [map_sub, ((mem_DdRE PD T τ z).1 hz2).2 k, smul_sub]
      abel
    rw [e]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_))
      (Submodule.sub_mem _ (mu_mem_others PD T τ k _ hz3) (Submodule.smul_mem _ _ hz3))
    rw [← hσ, mem_DcrisL]
    exact h2 σ
  · obtain ⟨c, hc⟩ : ∃ c, σ c - τ (algebraMap K₀ K c) ≠ 0 := by
      by_contra h
      push Not at h
      exact hσ (AlgHom.ext fun c => sub_eq_zero.1 (h c))
    have hz : z = 0 := by
      rw [← smul_eq_zero_iff_right hc, sub_smul, ← ((hN z).1 hz1).2 c, ((mem_DdRE PD T τ z).1 hz2).2, sub_self]
    rw [hz, sub_zero] at hz3
    exact Submodule.mem_sup_right (mu_mem_others PD T τ k _ hz3)
end Period
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
theorem ddR_le {AI : LocAinf l P} (ht : LocTied l P AI) (K LL : FinExt l) (T : Lt K LL)
    (hc : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1)
    (hc0 : Nat.card (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥(K0 K)) (hT : IsCrys (P.PD K) T.ρ)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) :
    DdR (P.PD K) T.ρ ≤ (DcrisL (P.PD K) T.ρ (τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1))).map
      (ιV (P.PD K) (LL := ↥LL.1) (V := T.V)) ⊔ others (P.PD K) T τ := by
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := (P.PD K).finK₀
  rw [Nat.card_eq_fintype_card] at hc hc0
  intro y hy
  obtain ⟨m, c, d, hd, rfl⟩ := (GlobalTheory.Per.CrisDR.isDR_of_isCrys l _ _ ht K LL T.V T.ρ hT).2 y hy
  exact Submodule.sum_mem _ fun j _ => mu_iota_mem (P.PD K) T hc hc0 τ (c j) (d j) (hd j)
end Local
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Period
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
theorem indep (τ : K →ₐ[Qp] LL) (ι : LL →ₐ[Qp] BdR) (hι : ∀ c, ι (τ c) = algebraMap K BdR c)
    (D : Submodule LL (T.V ⊗[Qp] B)) [FiniteDimensional LL D] (hD : finrank LL D = finrank LL T.V)
    (hle : DdR PD T.ρ ≤ D.map (ιV PD (LL := LL) (V := T.V)) ⊔ others PD T τ)
    (hspan : ∀ y : T.V ⊗[Qp] BdR, ∃ (m : ℕ) (b : Fin m → BdR) (d : Fin m → T.V ⊗[Qp] BdR),
      (∀ i, d i ∈ DdR PD T.ρ) ∧ y = ∑ i, mu Qp LL T.V (b i) (d i))
    (r : ℕ) (d : Fin r → T.V ⊗[Qp] B) (b : Fin r → BdR) (hd : ∀ a, d a ∈ D)
    (hli : LinearIndependent LL d)
    (h : ∑ a, mulVR T (b a) (ιV PD (LL := LL) (V := T.V) (d a)) ∈ compKer T ι) (a : Fin r) : b a = 0 := by
  let v := Module.finBasis LL T.V
  let A : D →+ (Fin (finrank LL T.V) → BdR) := (coords v ι).toAddMonoidHom.comp
    ((ιV PD (LL := LL) (V := T.V)) ∘ₗ D.subtype).toAddMonoidHom
  have hA : ∀ x : D, A x = coords v ι (ιV PD (LL := LL) (V := T.V) x) := fun _ => rfl
  have hl := indep_of_span ι hD A (fun c x => by rw [hA, hA, Submodule.coe_smul, map_smul, coords_smul])
    (by
      rw [eq_top_iff]
      intro f _
      obtain ⟨y, rfl⟩ := coords_surj v ι f
      obtain ⟨m, b, w, hw, rfl⟩ := hspan y
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [coords_mu]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨_, ⟨x, hx, rfl⟩, u, hu, e⟩ := Submodule.mem_sup.1 (hle (hw i))
      rw [← e, map_add, coords_ker T v ι u (others_le_compKer PD T τ ι hι hu), add_zero]
      exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    (fun a => ⟨d a, hd a⟩) (LinearIndependent.of_comp D.subtype hli)
  refine Fintype.linearIndependent_iff.1 hl b ?_ a
  have := coords_ker T v ι _ h
  rw [map_sum] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => (coords_mu v ι _ _).symm
end Period
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Period
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O)
theorem mem_FilV_of_comp {E : Type} [Field E] [Algebra Qp E] [Algebra K E] [Algebra E BdR]
    [IsScalarTower Qp E BdR] [IsScalarTower K E BdR] [FiniteDimensional Qp LL]
    (hE : Fintype.card (LL →ₐ[Qp] E) = finrank Qp LL) (τ : K →ₐ[Qp] LL) (ι : LL →ₐ[Qp] BdR) (a : ℤ)
    (hFil : ∀ c : E, ∀ b ∈ PD.Fil a, algebraMap E BdR c * b ∈ PD.Fil a)
    (htr : ∀ σ : LL →ₐ[Qp] E, (∀ k, σ (τ k) = algebraMap K E k) →
      ∃ g, ∀ c, PD.actdR g (ι c) = algebraMap E BdR (σ c))
    (y : T.V ⊗[Qp] BdR) (hy : y ∈ DdRE PD T.ρ τ)
    (h : y ∈ compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) a) : y ∈ FilV PD (LL := LL) (V := T.V) a := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_proj hE
    ((muHom Qp T.V BdR).comp (IsScalarTower.toAlgHom Qp E BdR))
    (Algebra.lsmul Qp Qp (T.V ⊗[Qp] BdR) : LL →ₐ[Qp] _) (fun a c => by
      refine LinearMap.ext fun x => ?_
      simp [muHom_apply LL])
  simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, muHom_apply LL, Algebra.lsmul_apply] at h2 h3 h4 h5
  obtain ⟨hy1, hy2⟩ := (mem_DdRE PD T τ y).1 hy
  rw [← h1 y]
  refine Submodule.sum_mem _ fun σ _ => ?_
  by_cases hσ : ∀ k, σ (τ k) = algebraMap K E k
  · obtain ⟨g, hg⟩ := htr σ hσ
    obtain ⟨u, hu, w, hw, e1⟩ := Submodule.mem_sup.1 h
    have hu' := act_compKer PD T g ι ((IsScalarTower.toAlgHom Qp E BdR).comp σ) hg u hu
    have hk : ∀ x ∈ compKer T ((IsScalarTower.toAlgHom Qp E BdR).comp σ), e σ x = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨c, y, rfl⟩ := hx
        rw [map_sub, h3, h2]
        exact sub_eq_zero.2 (h4 σ (σ c) y).symm
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [h3, hx, smul_zero]
    rw [← (mem_DdR PD T y).1 hy1 g, ← e1, map_add, map_add, hk _ hu', zero_add]
    exact h5 (FilV PD (LL := LL) (V := T.V) a).toAddSubgroup
      (fun c x hx => mu_FilV PD T a _ (hFil c) x hx) (fun c x hx => Submodule.smul_mem _ c hx) σ _
      (act_FilV PD T g a w hw)
  · push Not at hσ
    obtain ⟨k, hk⟩ := hσ
    have h6 : mu Qp LL T.V (algebraMap E BdR (σ (τ k) - algebraMap K E k)) (e σ y) = 0 := by
      rw [map_sub, mu_sub, ← h2, ← h4, ← IsScalarTower.algebraMap_apply, hy2, h3, sub_self]
    have h7 : e σ y = 0 := by
      rw [← mu_one (LL := LL) (e σ y), ← map_one (algebraMap E BdR), ← inv_mul_cancel₀ (sub_ne_zero.2 hk),
        map_mul, ← mu_mu, h6, map_zero]
    rw [h7]
    exact Submodule.zero_mem _
end Period
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
theorem mem_FilV_local [IsDomain P.R.BdR] (K LL : FinExt l) (T : Lt K LL) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR) (hι : ∀ c, ι (τ c) = algebraMap ↥K.1 P.R.BdR c) (a : ℤ)
    (y : T.V ⊗[ℚ_[l]] P.R.BdR) (hy : y ∈ DdRE (P.PD K) T.ρ τ)
    (h : y ∈ compKer T ι ⊔ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a) :
    y ∈ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a := by
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hE := AlgHom.card ℚ_[l] ↥LL.1 (Om l)
  obtain ⟨σ₀, hσ₀⟩ := exists_factor hE ι
  refine mem_FilV_of_comp (P.PD K) T hE τ ι a (om_mul_mem_Fil _ K a) (fun σ hσ => ?_) y hy h
  obtain ⟨g, hg⟩ := exists_conj K LL τ σ₀ σ (fun k => (algebraMap (Om l) P.R.BdR).injective
    (by rw [← hσ₀, hι]; rfl)) hσ
  exact ⟨g, fun c => by rw [P.PD_actdR, hσ₀, P.actQdR_Om, hg]⟩
end Local
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
theorem component_tied {AI : LocAinf l P} (ht : LocTied l P AI) (K LL : FinExt l) (T : Lt K LL)
    (hc : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1)
    (hc0 : Nat.card (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥(K0 K)) (hT : IsCrys (P.PD K) T.ρ)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (ι : ↥LL.1 →ₐ[ℚ_[l]] P.R.BdR)
    (hι : ∀ c, ι (τ c) = algebraMap ↥K.1 P.R.BdR c) (τ₀ : ↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)
    (hτ : τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) = τ₀) :
    (∀ (r : ℕ) (d : Fin r → T.V ⊗[ℚ_[l]] P.R.B) (b : Fin r → P.R.BdR), (∀ a, d a ∈ DcrisL (P.PD K) T.ρ τ₀) →
      LinearIndependent ↥LL.1 d →
      ∑ a, mulVR T (b a) (ιV (P.PD K) (LL := ↥LL.1) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0) ∧
    (∀ d ∈ DcrisL (P.PD K) T.ρ τ₀, ∀ a : ℤ,
      ιV (P.PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt (P.PD K) T τ a ↔
      ιV (P.PD K) (LL := ↥LL.1) (V := T.V) d ∈ compKer T ι ⊔ FilV (P.PD K) (LL := ↥LL.1) (V := T.V) a) ∧
    (∀ w ∈ DdRE (P.PD K) T.ρ τ, ∃ d ∈ DcrisL (P.PD K) T.ρ τ₀,
      ιV (P.PD K) (LL := ↥LL.1) (V := T.V) d - w ∈ others (P.PD K) T τ) ∧
    finrank ↥LL.1 ↥(DcrisL (P.PD K) T.ρ τ₀) = finrank ↥LL.1 T.V := by
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have hdim := (GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ ht K LL T.V T.ρ).1 hc0 hT τ₀
  have hle := ddR_le ht K LL T hc hc0 hT τ
  rw [hτ] at hle
  rw [Nat.card_eq_fintype_card] at hc
  have hspan := GlobalTheory.Per.DeRhamSpan.tied_deRham_span l _ _ ht K LL T.V T.ρ
    (GlobalTheory.Per.CrisDR.isDR_of_isCrys l _ _ ht K LL T.V T.ρ hT).1
  haveI := finite_DcrisL (P.PD K) T.ρ hT τ₀
  haveI : IsDomain P.R.BdR := (GlobalTheory.RegularRing.isField_of_tied ht).isDomain
  exact ⟨indep (P.PD K) T τ ι hι _ hdim hle hspan,
    fun d hd a => filAt_iff (P.PD K) T hc τ ι hι a (mem_FilV_local P K LL T τ ι hι a) τ₀ d hd,
    exists_lift (P.PD K) T τ _ hle, hdim⟩
end Local
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
namespace GlobalTheory.NL.CompD
set_option maxHeartbeats 1000000
theorem component : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) = W.emb i → (∀ (r : ℕ) (d : Fin r → T.V ⊗[ℚ_[l]] (D.loc l).R.B) (b : Fin r → (D.loc l).R.BdR), (∀ a, d a ∈ Di (HW l) h T i) → LinearIndependent ↥LL.1 d → ∑ a, mulVR T (b a) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0) ∧ (∀ d ∈ Di (HW l) h T i, ∀ a : ℤ, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt ((D.loc l).PD K) T τ a ↔ ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) a) ∧ (∀ w ∈ DdRE ((D.loc l).PD K) T.ρ τ, ∃ d ∈ Di (HW l) h T i, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d - w ∈ ⨆ (τ' : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (_ : τ' ≠ τ), DdRE ((D.loc l).PD K) T.ρ τ') ∧ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) = Module.finrank ↥LL.1 T.V := by
  intro D HW l _ K s LL h W T hT i ζ τ ι hC hτ
  obtain ⟨-, -, -, hc, hc0⟩ := Points.points D HW l K s LL h
  exact component_tied (D.locT l) K LL T hc hc0 hT τ ι hC.2.2 _ hτ
end GlobalTheory.NL.CompD
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.deRhamComponent_wachLetter_basis_filtration : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → τ.comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) = W.emb i → (∀ (r : ℕ) (d : Fin r → T.V ⊗[ℚ_[l]] (D.loc l).R.B) (b : Fin r → (D.loc l).R.BdR), (∀ a, d a ∈ Di (HW l) h T i) → LinearIndependent ↥LL.1 d → ∑ a, mulVR T (b a) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0) ∧ (∀ d ∈ Di (HW l) h T i, ∀ a : ℤ, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt ((D.loc l).PD K) T τ a ↔ ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) a) ∧ (∀ w ∈ DdRE ((D.loc l).PD K) T.ρ τ, ∃ d ∈ Di (HW l) h T i, ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d - w ∈ ⨆ (τ' : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (_ : τ' ≠ τ), DdRE ((D.loc l).PD K) T.ρ τ') ∧ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) = Module.finrank ↥LL.1 T.V := by
  first | exact @GlobalTheory.NL.CompD.component | exact GlobalTheory.NL.CompD.component | (intros; apply GlobalTheory.NL.CompD.component <;> assumption)
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.NL.LevInj
section Series
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
theorem core {H A N : Type} [AddCommGroup H] [Module (PowerSeries L) H] [CommRing A] [AddCommGroup N]
    [Module A N] (c : H →+ (ℤ → M)) (hinj : Function.Injective c)
    (hc : ∀ (e : PowerSeries L) (y : H), c (e • y) = conv e (c y))
    (lev : A →+* PowerSeries L) (ex : N →+ (ℤ → M)) (Ex : N → H) (hEx : ∀ x, c (Ex x) = ex x)
    (hsm : ∀ a x, ex (a • x) = conv (lev a) (ex x))
    (D : Submodule L M) (hF : Full D (latSpan ex)) (r : ℕ) (hr : r ≤ Module.finrank L D)
    (nb : Module.Basis (Fin r) A N) :
    (∀ e : Fin r → PowerSeries L, ∑ j, conv (e j) (ex (nb j)) = 0 → e = 0) ∧
    (∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L, f = ∑ j, conv (e j) (ex (nb j))) ∧
    ∀ (y : N) (k : ℕ), (∃ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∀ j : ℤ, ex y j = f (j - k)) ↔
      ∀ j, nb.repr y j ∈ (Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}).comap lev := by
  set u : Fin r → H := fun j => Ex (nb j) with hu
  have hsum : ∀ e : Fin r → PowerSeries L, c (∑ j, e j • u j) = ∑ j, conv (e j) (ex (nb j)) := by
    intro e
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hc, hEx]
  have hy : ∀ y, Ex y = ∑ j, lev (nb.repr y j) • u j := by
    intro y
    apply hinj
    rw [hsum, hEx]
    conv_lhs => rw [← nb.sum_repr y, map_sum]
    exact Finset.sum_congr rfl fun j _ => hsm _ _
  have h2 : ∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L,
      f = c (∑ j, e j • u j) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨e, x, rfl⟩ := hf
      refine ⟨fun j => e * lev (nb.repr x j), ?_⟩
      rw [← hEx, ← hc, hy, Finset.smul_sum]
      simp only [mul_smul]
    | zero => exact ⟨0, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨e, rfl⟩ := hf
      obtain ⟨e', rfl⟩ := hg
      exact ⟨e + e', by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]⟩
    | smul s f _ hf =>
      obtain ⟨e, rfl⟩ := hf
      refine ⟨fun j => PowerSeries.C s * e j, ?_⟩
      rw [← conv_C, ← hc, Finset.smul_sum]
      simp only [mul_smul]
  have hli : LinearIndependent (PowerSeries L) u := by
    obtain ⟨d, hd⟩ := exists_linearIndependent_of_le_finrank hr
    have hd' : LinearIndependent L (fun a => (d a : M)) := hd.map' D.subtype (Submodule.ker_subtype _)
    obtain ⟨m, hm⟩ := hF
    have hw : ∀ a, (Pi.single (m : ℤ) (d a : M) : ℤ → M) ∈ (latSpan ex : Submodule L (ℤ → M)) := by
      intro a
      refine hm _ (fun k => ?_) (fun k hk => Pi.single_eq_of_ne hk.ne _)
      by_cases hk : k = m
      · subst hk
        simp
      · rw [Pi.single_eq_of_ne hk]
        exact D.zero_mem
    choose E hE using fun a => h2 _ (hw a)
    refine indep_of_span u (fun a => ∑ j, E a j • u j) ?_ fun a =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    ext n
    have h1 := congrFun (congrArg c hg) ((m : ℤ) + n)
    rw [map_sum, map_zero, Finset.sum_apply] at h1
    simp only [hc, ← hE, conv_single, Pi.zero_apply] at h1
    simpa using Fintype.linearIndependent_iff.1 hd' _ h1 a
  refine ⟨fun e he => ?_, fun f hf => ?_, fun y k => ⟨?_, fun h => ?_⟩⟩
  · rw [← hsum] at he
    funext j
    exact Fintype.linearIndependent_iff.1 hli e (hinj (he.trans (map_zero c).symm)) j
  · obtain ⟨e, rfl⟩ := h2 f hf
    exact ⟨e, hsum e⟩
  · rintro ⟨f, hf, hk⟩ j
    obtain ⟨e, rfl⟩ := h2 f hf
    have h3 : Ex y = (PowerSeries.X : PowerSeries L) ^ k • ∑ j, e j • u j := by
      apply hinj
      funext j
      rw [hc, conv_X_pow, hEx, hk]
    rw [hy, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
    simp only [← mul_smul, ← sub_smul] at h3
    have h4 := Fintype.linearIndependent_iff.1 hli _ h3 j
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    exact ⟨e j, sub_eq_zero.1 h4⟩
  · simp only [Ideal.mem_comap, Ideal.mem_span_singleton] at h
    choose e he using h
    refine ⟨c (∑ j, e j • u j), ?_, fun j => ?_⟩
    · rw [hsum]
      exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨e j, nb j, rfl⟩
    · refine Eq.trans ?_ (conv_X_pow (L := L) k _ j)
      rw [← hc, ← hEx, hy, Finset.smul_sum]
      simp only [he, mul_smul]
end Series
end GlobalTheory.NL.LevInj
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.NL.LevInj
section Series
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
theorem core' {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (lev : A →+* PowerSeries L) (ex : N →+ (ℤ → M)) (hb : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0)
    (hsm : ∀ a x, ex (a • x) = conv (lev a) (ex x))
    (D : Submodule L M) (hF : Full D (latSpan ex)) (r : ℕ) (hr : r ≤ Module.finrank L D)
    (nb : Module.Basis (Fin r) A N) :
    (∀ e : Fin r → PowerSeries L, ∑ j, conv (e j) (ex (nb j)) = 0 → e = 0) ∧
    (∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L, f = ∑ j, conv (e j) (ex (nb j))) ∧
    ∀ (y : N) (k : ℕ), (∃ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∀ j : ℤ, ex y j = f (j - k)) ↔
      ∀ j, nb.repr y j ∈ (Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}).comap lev := by
  letI : Module (PowerSeries L) (HahnModule ℤ L M) := Module.compHom _ (HahnSeries.ofPowerSeries ℤ L)
  let c : HahnModule ℤ L M →+ (ℤ → M) :=
    AddMonoidHom.mk' (fun y => ((HahnModule.of L).symm y).coeff) (fun _ _ => rfl)
  have hbd : ∀ x, BddBelow (Function.support (ex x)) := fun x => by
    obtain ⟨m, hm⟩ := hb x
    exact ⟨m, fun k hk => not_lt.1 fun h => hk (hm k h)⟩
  exact core c (fun a b h => (HahnModule.of L).symm.injective (HahnSeries.ext h))
    (fun e y => coeff_smul_hahn e y) lev ex
    (fun x => HahnModule.of L (HahnSeries.ofSuppBddBelow (ex x) (hbd x))) (fun _ => rfl) hsm D hF r hr nb
end Series
end GlobalTheory.NL.LevInj
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.NL.LevInj
theorem expansion_basis : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) → Full (Di (HW l) h T i) (Lat C h T i ζ) → (∀ (a : AA K LL) (x : ↥(W.N T)), ex C h T i ζ (a • x) = conv (W.lev i ζ a) (ex C h T i ζ x)) ∧ ∀ (r : ℕ) (nb : Module.Basis (Fin r) (AA K LL) ↥(W.N T)), (∀ e : Fin r → PowerSeries ↥LL.1, ∑ j, conv (e j) (ex C h T i ζ (nb j)) = 0 → e = 0) ∧ (∀ f ∈ Lat C h T i ζ, ∃ e : Fin r → PowerSeries ↥LL.1, f = ∑ j, conv (e j) (ex C h T i ζ (nb j))) ∧ ∀ (y : ↥(W.N T)) (k : ℕ), (∃ f ∈ Lat C h T i ζ, ∀ j : ℤ, ex C h T i ζ y j = f (j - k)) ↔ ∀ j, nb.repr y j ∈ van W i ζ k := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ _ hF
  have hsm : ∀ (a : AA K LL) (x : ↥(W.N T)), ex C h T i ζ (a • x) = conv (W.lev i ζ a) (ex C h T i ζ x) :=
    lift_smul W T i ζ _ ((C.C K s LL h).tie.levN_eq T i ζ)
  refine ⟨hsm, fun r nb => ?_⟩
  haveI := LL.2
  haveI : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  have hr : r ≤ Module.finrank ↥LL.1 ↥(Di (HW l) h T i) := by
    rw [card_eq_rank W T hT r nb,
      (GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ (D.locT l) K LL T.V T.ρ).1 (card_emb W) hT]
    exact rank_le T
  exact core' (levRing W i ζ) ((C.C K s LL h).tie.levB T i ζ) ((C.C K s LL h).tie.levB_supp T i ζ)
    hsm _ hF r hr nb
end GlobalTheory.NL.LevInj
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wachExpansion_basis_divisibility : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), (∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j)) → Full (Di (HW l) h T i) (Lat C h T i ζ) → (∀ (a : AA K LL) (x : ↥(W.N T)), ex C h T i ζ (a • x) = conv (W.lev i ζ a) (ex C h T i ζ x)) ∧ ∀ (r : ℕ) (nb : Module.Basis (Fin r) (AA K LL) ↥(W.N T)), (∀ e : Fin r → PowerSeries ↥LL.1, ∑ j, conv (e j) (ex C h T i ζ (nb j)) = 0 → e = 0) ∧ (∀ f ∈ Lat C h T i ζ, ∃ e : Fin r → PowerSeries ↥LL.1, f = ∑ j, conv (e j) (ex C h T i ζ (nb j))) ∧ ∀ (y : ↥(W.N T)) (k : ℕ), (∃ f ∈ Lat C h T i ζ, ∀ j : ℤ, ex C h T i ζ y j = f (j - k)) ↔ ∀ j, nb.repr y j ∈ van W i ζ k := by
  first | exact @GlobalTheory.NL.LevInj.expansion_basis | exact GlobalTheory.NL.LevInj.expansion_basis | (intros; apply GlobalTheory.NL.LevInj.expansion_basis <;> assumption)
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.NL.PerS
set_option synthInstance.maxHeartbeats 200000
theorem image : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → ∃ Ψ : ↥(W.N T) → T.V ⊗[ℚ_[l]] (D.loc l).R.BdR, (∀ x, Ψ x ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0) ∧ (∀ z ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → (D.loc l).R.BdR) (x : Fin m → ↥(W.N T)), (∀ j, b j ∈ ((D.loc l).PD K).Fil 0) ∧ z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι) ∧ ∀ (x : ↥(W.N T)) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex C h T i ζ x r = 0) → ∃ c : ℤ, ∀ M : ℕ, mulVR T (tS (D.loc l) s ^ a) (Ψ x) - ∑ r ∈ Finset.range M, mulVR T (tS (D.loc l) s ^ r) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex C h T i ζ x ((r : ℤ) - (a : ℤ)))) ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) ((M : ℤ) - c) := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ τ ι hcomp
  obtain ⟨m, hS1, hS2⟩ := GlobalTheory.NL.SandArb.sandwich D HW F l K s LL h T hT
  obtain ⟨hX, -, hinj, -⟩ := GlobalTheory.NL.IoXQ.main D HW F l K s LL h
  have hι0 : ∀ c, ι c ∈ ((D.loc l).PD (Formalism.MainNotions.LocalSituation.botExt l)).Fil 0 := fun c =>
    GlobalTheory.ExpImage.EmbFil.emb_mem_fil_zero l (D.loc l) (D.locA l) (D.locT l) LL ι c
  have hι : ∀ c, ι c ∈ ((D.loc l).PD K).Fil 0 := fun c =>
    (Set.ext_iff.1 ((D.loc l).PD_Fil (Formalism.MainNotions.LocalSituation.botExt l) K 0) (ι c)).1 (hι0 c)
  exact core (Cm l) h T hT i ζ τ ι hcomp hι m hinj _ (congrArg (fun z => inclR LL z ^ m) hX) hS1 hS2
end GlobalTheory.NL.PerS
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wach_image_deRham_plus_component_level : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ ι, Comp (HW l) h i ζ τ ι → ∃ Ψ : ↥(W.N T) → T.V ⊗[ℚ_[l]] (D.loc l).R.BdR, (∀ x, Ψ x ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0) ∧ (∀ z ∈ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → (D.loc l).R.BdR) (x : Fin m → ↥(W.N T)), (∀ j, b j ∈ ((D.loc l).PD K).Fil 0) ∧ z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι) ∧ ∀ (x : ↥(W.N T)) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex C h T i ζ x r = 0) → ∃ c : ℤ, ∀ M : ℕ, mulVR T (tS (D.loc l) s ^ a) (Ψ x) - ∑ r ∈ Finset.range M, mulVR T (tS (D.loc l) s ^ r) (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (ex C h T i ζ x ((r : ℤ) - (a : ℤ)))) ∈ compKer T ι ⊔ FilV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) ((M : ℤ) - c) := by
  first | exact @GlobalTheory.NL.PerS.image | exact GlobalTheory.NL.PerS.image | (intros; apply GlobalTheory.NL.PerS.image <;> assumption)
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
namespace GlobalTheory.NL.FullLevel
set_option maxHeartbeats 1600000
theorem full_lat : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → Full (Di (HW l) h T i) (Lat C h T i ζ) := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ hζ
  obtain ⟨h1, h2, -, -, hc⟩ := Points.points D HW l K s LL h
  obtain ⟨τ, hτ⟩ := h1 i ζ hζ
  obtain ⟨-, -, ι, hι⟩ := h2 i ζ τ hτ
  obtain ⟨Ψ, -, hspan, hΨ⟩ := GlobalTheory.T.wach_image_deRham_plus_component_level D HW F Cm l K s LL h T hT i ζ τ ι hι
  obtain ⟨ev, hev, -, ht, -⟩ := EvdR.exists_ev_dR D l K LL s ι
  have := GlobalTheory.Per.LetterDim.finite_Dcris ((D.loc l).PD K) T.ρ hT
  have : Module.Finite ↥LL.1 ↥(Di (HW l) h T i) :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : Di (HW l) h T i ≤ Dcris _ T.ρ))
      (Submodule.inclusion_injective _)
  refine full_of_span ((D.loc l).PD K) T ι (Di (HW l) h T i)
    ((GlobalTheory.Per.LetterDim.tied_letter_component_finrank l _ _ (D.locT l) K LL T.V T.ρ).1 hc hT _)
    (ex C h T i ζ) (fun x k => (C.C K s LL h).tie.levB_mem T i ζ x k)
    (fun x => (C.C K s LL h).tie.levB_supp T i ζ x) (tS (D.loc l) s) ht ev hev Ψ (fun z hz => ?_) hΨ
  obtain ⟨m, b, x, -, hx⟩ := hspan z hz
  exact ⟨m, b, x, hx⟩
end GlobalTheory.NL.FullLevel
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wach_expansions_span_full_lattice : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1), IsPrimitiveRoot ζ (l ^ s) → Full (Di (HW l) h T i) (Lat C h T i ζ) := by
  first | exact @GlobalTheory.NL.FullLevel.full_lat | exact GlobalTheory.NL.FullLevel.full_lat | (intros; apply GlobalTheory.NL.FullLevel.full_lat <;> assumption)
end
section
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
namespace GlobalTheory.NL.LatFil
set_option maxHeartbeats 1600000
theorem lat_eq_fil : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let _W := (HW l).W K s LL h; let _E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ, Pt (HW l) h i ζ τ → ∀ f : ℤ → T.V ⊗[ℚ_[l]] (D.loc l).R.B, f ∈ Lat C h T i ζ ↔ (∃ m : ℤ, ∀ k < m, f k = 0) ∧ ∀ k : ℤ, f k ∈ Di (HW l) h T i ∧ ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (f k) ∈ FilAt ((D.loc l).PD K) T τ (-k) := by
  intro D HW F Cm l _ K s LL h W E C T hT i ζ τ hpt f
  obtain ⟨hprim, hτ, ι, hcomp⟩ := (@GlobalTheory.NL.Points.points D HW l _ K s LL h).2.1 i ζ τ hpt
  have hfull := GlobalTheory.T.wach_expansions_span_full_lattice D HW F Cm l K s LL h T hT i ζ hprim
  have hgr := @GlobalTheory.NL.GradedLat.graded_of_level_le D HW F Cm l _ K s LL h T hT i ζ hprim.pow_eq_one hfull
  obtain ⟨nb⟩ := @GlobalTheory.NL.N_basis D HW F l _ K s LL h T hT
  have hgen := ((GlobalTheory.T.wachExpansion_basis_divisibility D HW F Cm l K s LL h T hT i ζ ⟨s, hprim⟩ hfull).2 _ nb).2.1
  obtain ⟨ev, hev, hdiv, htu, ht, sep⟩ := @GlobalTheory.NL.EvdR.exists_ev_dR D l _ K LL s ι
  obtain ⟨Ψ, hΨ0, hΨs, hΨr⟩ := GlobalTheory.T.wach_image_deRham_plus_component_level D HW F Cm l K s LL h T hT i ζ τ ι hcomp
  have hfil := (GlobalTheory.T.deRhamComponent_wachLetter_basis_filtration D HW l K s LL h T hT i ζ τ ι hcomp hτ).2.1
  have anti : Antitone ((D.loc l).PD K).Fil := antitone_int_of_succ_le ((D.loc l).PD K).Fil_anti
  have hι : ∀ c, ι c ∈ ((D.loc l).PD K).Fil 0 := fun c => by
    have h1 := anti (show (0 : ℤ) ≤ ((1 : ℕ) : ℤ) by simp) (hev (PowerSeries.C c) 1)
    have h2 := (hdiv (PowerSeries.C c) 0).2 (by simp)
    simpa using sub_mem h2 h1
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  let bV := Module.finBasis ↥LL.1 T.V
  have hΛ : ∀ g, g ∈ Lat (Cm l) h T i ζ ↔
      ∃ e : Fin _ → PowerSeries ↥LL.1, g = ∑ j, conv (e j) (ex (Cm l) h T i ζ (nb j)) := fun g =>
    ⟨hgen g, fun ⟨e, he⟩ => he ▸ sum_mem fun j _ => Submodule.subset_span ⟨e j, nb j, rfl⟩⟩
  have hD : ∀ g ∈ Lat (Cm l) h T i ζ, ∀ k, g k ∈ Di (HW l) h T i := fun g hg k => by
    obtain ⟨e, rfl⟩ := (hΛ g).1 hg
    rw [Finset.sum_apply]
    exact sum_mem fun j _ => conv_mem _ _ _ (fun r => ((Cm l).C K s LL h).tie.levB_mem T i ζ _ r) k
  obtain ⟨m₀, hm₀⟩ := hfull
  have main : ∀ d ∈ Di (HW l) h T i, ∀ k : ℤ, Pi.single k d ∈ Lat (Cm l) h T i ζ ↔
      ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) d ∈ FilAt ((D.loc l).PD K) T τ (-k) := by
    intro d hd k
    rw [hfil d hd, mem_sup_iff _ T ι bV hι]
    refine single_mem_iff anti ((D.loc l).PD K).Fil_exh sep ((D.loc l).PD K).Fil_mul ht htu ι hι ev hev hdiv
      (finrank_le T)
      (fun α => (crd T ι (bV.coord α)).toAddMonoidHom.comp
        (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V)).toAddMonoidHom)
      (fun α c d => ?_) (ex (Cm l) h T i ζ) (fun x α => crd T ι (bV.coord α) (Ψ x))
      (fun x α => crd_filV _ T ι hι _ _ (hΨ0 x)) (fun z hz => ?_) (fun x a ha α => ?_) nb
      (fun x => ((Cm l).C K s LL h).tie.levB_supp T i ζ x) _ hΛ
      (fun x => Submodule.subset_span ⟨1, x, (conv_one _).symm⟩) d m₀ (fun k hk => hm₀ _ (fun r => ?_) fun r hr => ?_) k
    · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, crd_smul]
    · obtain ⟨m, b, x, hb, hx⟩ := hΨs _ (sum_tmul_mem_filV _ T bV 0 z hz)
      refine ⟨m, b, x, hb, fun α => ?_⟩
      have := crd_compKer T ι (bV.coord α) hx
      rw [map_sub, crd_sum_tmul, map_sum, sub_eq_zero] at this
      simpa only [crd_mulVR] using this
    · obtain ⟨c, hc⟩ := hΨr x a ha
      refine ⟨c, fun M => ?_⟩
      have := crd_sup _ T ι hι (bV.coord α) _ (hc M)
      rw [map_sub, map_sum] at this
      simp only [crd_mulVR] at this
      exact this
    · by_cases hr : r = k
      · rw [hr, Pi.single_eq_same]; exact hd
      · rw [Pi.single_eq_of_ne hr]; exact zero_mem _
    · exact Pi.single_eq_of_ne (by omega) _
  rw [hgr f]
  refine and_congr_right fun _ => forall_congr' fun k => ⟨fun hk => ?_, fun hk => (main _ hk.1 k).2 hk.2⟩
  have hd : f k ∈ Di (HW l) h T i := by simpa using hD _ hk k
  exact ⟨hd, (main _ hd k).1 hk⟩
end GlobalTheory.NL.LatFil
end
end
section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.wach_lattice_eq_filtration_sum_at_level : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; let E := ((F l).E K s LL h).tie; let C := Cm l; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ (i : Let K) (ζ : ↥LL.1) τ, Pt (HW l) h i ζ τ → ∀ f : ℤ → T.V ⊗[ℚ_[l]] (D.loc l).R.B, f ∈ Lat C h T i ζ ↔ (∃ m : ℤ, ∀ k < m, f k = 0) ∧ ∀ k : ℤ, f k ∈ Di (HW l) h T i ∧ ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V) (f k) ∈ FilAt ((D.loc l).PD K) T τ (-k) := by
  first | exact @GlobalTheory.NL.LatFil.lat_eq_fil | exact GlobalTheory.NL.LatFil.lat_eq_fil | (intros; apply GlobalTheory.NL.LatFil.lat_eq_fil <;> assumption)
end
section
noncomputable section
namespace GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
theorem linesAt_of_record (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (l : ℕ) [Fact l.Prime] {K LL : FinExt l} (hA : CaseA K LL)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Multiset ℤ)
    (hc : CrysWith ((D.loc l).PD K) ((HW l).W K 1 LL hA.2.2).emb T.ρ U) (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) :
    ∃ ζ : ↥LL.1, IsPrimitiveRoot ζ l ∧ LinesAt ((HW l).W K 1 LL hA.2.2) T i ζ (U i) := by
  obtain ⟨ζ, τ, hpt, hζ⟩ := GlobalTheory.exists_isPt_primitiveRoot (HW l) hA.2.2 i
  have hbij : Function.Bijective (algebraMap ↥(K0 K) ↥K.1) :=
    ⟨(algebraMap ↥(K0 K) ↥K.1).injective, fun x => ⟨⟨x.1, x.2, hA.1 x.2⟩, rfl⟩⟩
  have hτ : (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.resEmb hA.2.2 τ).comp (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1) =
      ((HW l).W K 1 LL hA.2.2).emb i := AlgHom.ext fun x => hpt.1 x _ rfl
  obtain ⟨hfd, hr, hfil⟩ :=
    (GlobalTheory.T.map_Dcris_eq_DdR_crystalline_unramified l (D.loc l) (D.locA l) (D.locT l) K LL hbij T.V T.ρ hc.1).2 (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.resEmb hA.2.2 τ)
  rw [hτ] at hfil
  obtain ⟨u, d, hu, hd, hs⟩ := GlobalTheory.Per.Sen.adapted_basis_jumps
    (DdRE ((D.loc l).PD K) T.ρ (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.resEmb hA.2.2 τ))
    (FildR ((D.loc l).PD K) T.ρ (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.resEmb hA.2.2 τ)) (U i) _ hr
    (fun a b hab => inf_le_inf_left _ (GlobalTheory.Per.FilCount.filV_antitone ((D.loc l).PD K) hab)) (fun a => inf_le_left)
    (fun x hx => (GlobalTheory.Per.FilCount.filV_exhaustive ((D.loc l).PD K) (LL := ↥LL.1) x).imp fun a ha => ⟨hx, ha⟩)
    (fun x hx => GlobalTheory.Cmp.JumpDict.filV_sep ((D.loc l).PD K) (LL := ↥LL.1) x fun a => (hx a).2)
    (hc.2 i _ fun x => congrArg (fun f => f x) hτ)
  have hP : GlobalTheory.NL.Pt (HW l) hA.2.2 i ζ (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.resEmb hA.2.2 τ) :=
    ⟨τ, hpt, fun x y hxy => congrArg τ (Subtype.ext hxy.symm)⟩
  refine ⟨ζ, by simpa using hζ, u, d, hu, hd, spanIsLines_of_coeff (ιV ((D.loc l).PD K) (LL := ↥LL.1) (V := T.V))
    (GlobalTheory.NL.ex (Cm l) hA.2.2 T i ζ) (((Cm l).C K 1 LL hA.2.2).tie.levB_supp T i ζ) _
    (((Cm l).C K 1 LL hA.2.2).tie.levN_eq T i ζ)
    (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.FilLet ((HW l).W K 1 LL hA.2.2) T i (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.resEmb hA.2.2 τ))
    (GlobalTheory.T.wach_lattice_eq_filtration_sum_at_level D HW F Cm l K 1 LL hA.2.2 T hc.1 i ζ _ hP) u d fun a => ?_⟩
  exact (GlobalTheory.Per.FilLetUnram.toDR_FilLet _ T i _ a hbij.2 hτ (hfil a)).trans (hs a)
end GlobalTheory.SenOperator
end
end
section
noncomputable section
namespace GlobalTheory.SenLines
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory.WachTie.MatF
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
    (J : O⟦X⟧ →ₐ[O] O⟦X⟧) {r : ℕ} (b : Module.Basis (Fin r) (LetA O n) ↥(W.N T)) (i : ZMod n)
end Generic
end GlobalTheory.SenLines
end
end
section
noncomputable section
namespace GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
theorem senOp_at [CharZero LL] (hinj : Function.Injective (algebraMap O LL)) {g : W.Gam}
    {J : O⟦X⟧ →ₐ[O] O⟦X⟧} (hJ : QFrame W g J) (U : ZMod n → Multiset ℤ)
    (hD : ∀ i (j' : ℤ), 0 < j' → DiagQuot W T g 1 i 0 j' (eigMs LL PD.p (U i) 0 0 j'))
    (c : ℤ → O) (hc : IsC PD LL c) :
    ∃ ν : Module.End O ↥(W.NΔ T), (∀ y : ↥(W.NΔ T), W.γD T g y - y = W.π₀ • ((ν y : ↥(W.NΔ T)) : W.DD T)) ∧
    (∀ (i : ZMod n) (s : ℕ) (y : ↥(W.NΔ T)), ∃ z ∈ W.N T, (letE i : LetA O n) •
      ((Polynomial.aeval ν (∏ m ∈ ((Finset.range s) ×ˢ (U i).toFinset).image (fun p => (p.1 : ℤ) - p.2),
        (Polynomial.X - Polynomial.C (c m))) y : ↥(W.NΔ T)) : W.DD T) = (W.π₀ + (PD.p : LetA O n)) ^ s • z) ∧
    ∀ (m : ℕ) (b : Fin m → ↥(W.NΔ T)), LinearIndependent (LetA O n) (fun j => (b j : W.DD T)) →
      W.N T = Submodule.span (LetA O n) (Set.range fun j => (b j : W.DD T)) →
      ∀ i : ZMod n, ∃ A : Matrix (Fin m) (Fin m) O,
        A.charpoly = ((U i).map fun u => Polynomial.X - Polynomial.C (c (-u))).prod ∧
        ∀ j, ∃ z ∈ W.N T, (letE i : LetA O n) • (((ν (b j) - ∑ j', A j' j • b j' : ↥(W.NΔ T))) : W.DD T) =
          (W.π₀ + (PD.p : LetA O n)) • z := by
  have hcc : ∀ a, algebraMap O LL (c a) = ((cc PD.p a : ℚ) : LL) := fun a => by
    have h0 : (PD.p : LL) ≠ 0 := Nat.cast_ne_zero.2 PD.hp.ne_zero
    have h1 := hc a
    simp only [cc]
    push_cast
    rw [eq_div_iff (neg_ne_zero.2 h0)]
    linear_combination -h1
  choose nb hnb using fun i => (hD i 1 one_pos).2.2.2.2.1
  obtain ⟨ν, hν, hpr⟩ := exists_glue W T g nb hnb
  refine ⟨ν, hν, fun i s y => ?_, fun m b hli hsp i => ?_⟩
  · rw [← pr_apply]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact exists_of_mem_qN W T i 0 (Subtype.property _)
    obtain ⟨-, hfree, -, -, -, hall⟩ := hD i s (by exact_mod_cast hs)
    obtain ⟨hst, hd⟩ := hall _ (hnb i)
    refine exists_of_mem_qN W T i s ?_
    rw [aeval_intertwine _ _ _ (hpr i)]
    refine (Submodule.Quotient.mk_eq_zero ((qN W T i s).submoduleOf (qN W T i 0))).1 ?_
    rw [← Submodule.mkQ_apply, aeval_intertwine (Submodule.mkQ _) (nb i) (Submodule.mapQ _ _ (nb i) hst) (fun _ => rfl),
      aeval_eq_zero_of_diagWith hinj _ _ hd, LinearMap.zero_apply]
    intro x hx
    obtain ⟨u, hu, hx⟩ := Multiset.mem_bind.1 hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨hj0, hj1⟩ := Finset.mem_Ico.1 (Finset.mem_def.2 hj)
    rw [map_prod]
    refine Finset.prod_eq_zero (i := j - (u - 0)) (Finset.mem_image.2 ⟨(j.toNat, u), Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Multiset.mem_toFinset.2 hu⟩, by simp only; omega⟩) ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hcc, sub_self]
  · obtain ⟨-, hfree, hfin, -, -, hall⟩ := hD i 1 one_pos
    obtain ⟨hst, hd⟩ := hall _ (hnb i)
    obtain ⟨Qu, hQ⟩ : IsUnit (algebraMap (LetA O n) W.EE (qΔ W)) := hJ.2.2.2.2.2.2
    let b' : Module.Basis (Fin m) (LetA O n) ↥(W.N T) :=
      (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp.symm)
    have hb' : ∀ k, (b' k : W.DD T) = b k := fun k => by simp [b']
    have hb : ∀ k, (b' k : W.DD T) ∈ W.NΔ T := fun k => by rw [hb']; exact (b k).2
    obtain ⟨θ, hθ⟩ := exists_theta W T J b' i hJ hb Qu hQ 0
    obtain ⟨β, hβ⟩ := exists_basis_quot ((qN W T i 1).submoduleOf (qN W T i 0)) θ fun d => by
      have := theta_mem W T J b' i hJ hb Qu hQ zero_le_one d
      rw [← hθ] at this
      exact Iff.trans this (by simp)
    have hβ' : ∀ j, β j = Submodule.Quotient.mk (pr W T i (b j)) := fun j => by
      rw [hβ]
      congr 1
      apply Subtype.ext
      rw [hθ, zpow_zero, one_smul, th_apply, Finset.sum_eq_single j (fun k _ hk => by
        simp [Pi.single_eq_of_ne hk]) (by simp), pr_apply, hb', Pi.single_eq_same, map_one, letE]
    refine ⟨LinearMap.toMatrix β β (Submodule.mapQ _ _ (nb i) hst), ?_, fun j => ?_⟩
    · have e1 : eigMs LL PD.p (U i) 0 0 1 = ((U i).map fun x => c (-x)).map (algebraMap O LL) := by
        rw [eigMs, show Finset.Ico (0 : ℤ) 1 = {0} from rfl, Multiset.map_map, ← Multiset.bind_singleton]
        refine Multiset.bind_congr fun x _ => ?_
        simp only [Finset.singleton_val, Multiset.map_singleton, Function.comp, hcc, sub_zero, zero_sub]
      rw [e1] at hd
      rw [LinearMap.charpoly_toMatrix, charpoly_of_integral hinj _ _ hd, Multiset.map_map]
      rfl
    · rw [← pr_apply, ← pow_one (W.π₀ + (PD.p : LetA O n))]
      refine exists_of_mem_qN W T i 1 ?_
      rw [Nat.cast_one, ← Submodule.subtype_apply, ← Submodule.mem_comap]
      refine (Submodule.Quotient.mk_eq_zero ((qN W T i 1).submoduleOf (qN W T i 0))).1 ?_
      rw [← Submodule.mkQ_apply, map_sub, map_sub, hpr, map_sum, map_sum, sub_eq_zero]
      simp only [map_smul, Submodule.mkQ_apply, ← hβ', LinearMap.toMatrix_apply]
      rw [β.sum_repr, hβ']
      rfl
end Generic
end GlobalTheory.SenOperator
end
end
section
noncomputable section
namespace GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
section Generic
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K] [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K] {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B] [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR] [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
omit T
theorem senOp_of_diag [CharZero LL] (hinj : Function.Injective (algebraMap O LL))
    (h : ∀ (T : LocLat G Qp LL O) (U : ZMod n → Multiset ℤ), CrysWith PD W.emb T.ρ U → ∀ g : W.Gam,
      (W.χΓ g : O) = 1 + (PD.p : O) → (∃ J, QFrame W g J) ∧
        ∀ i (j' : ℤ), 0 < j' → DiagQuot W T g 1 i 0 j' (eigMs LL PD.p (U i) 0 0 j')) : SenOp W := by
  intro T U hcr g hg c hc
  obtain ⟨⟨J, hJ⟩, hD⟩ := h T U hcr g hg
  exact senOp_at W T hinj hJ U hD c hc
end Generic
end GlobalTheory.SenOperator
end
end
section
noncomputable section
namespace GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
set_option maxHeartbeats 1000000
theorem senOp_of_lines {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P}
    {E : LocFon l P AI H} (C : LocCmpT l P AI H E) {K LL : FinExt l} (hA : CaseA K LL)
    (hL : ∀ (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Multiset ℤ),
      CrysWith (P.PD K) (H.W K 1 LL hA.2.2).emb T.ρ U → ∀ i,
      ∃ ζ : ↥LL.1, IsPrimitiveRoot ζ l ∧ LinesAt (H.W K 1 LL hA.2.2) T i ζ (U i)) :
    SenOp (H.W K 1 LL hA.2.2) := by
  have hinj : Function.Injective (algebraMap ↥(OL LL) ↥LL.1) := Subtype.val_injective
  refine senOp_of_diag _ hinj fun T U hcr g hg => ?_
  have hp := P.PD_p K
  obtain ⟨hdvr, -, hl⟩ := GlobalTheory.FinExtIntegers.dvr_complete LL
  obtain ⟨hcard, J, hJ⟩ := GlobalTheory.SenLines.exists_qFrame P K LL (H.W K 1 LL hA.2.2) g hA (by rw [hg, hp])
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  have hχ : algebraMap ↥(OL LL) ↥LL.1 ((H.W K 1 LL hA.2.2).χΓ g : ↥(OL LL)) = 1 + ((P.PD K).p : ↥LL.1) := by
    rw [hg, map_add, map_one, map_natCast]
  have hl' : ¬ IsUnit (((P.PD K).p : ℕ) : ↥(OL LL)) := hp.symm ▸ hl
  obtain ⟨b₀⟩ := GlobalTheory.WachFree.wach_free P H K 1 LL hA.2.2 T hcr.1
  obtain ⟨b, hb⟩ := GlobalTheory.WachTie.exists_invariant_basis _ T hcard ⟨b₀.reindex (finCongr (finrank_lattice T.L))⟩
  refine ⟨⟨J, hJ⟩, fun i j' hj => ?_⟩
  obtain ⟨ζ, hζ, hlines⟩ := hL T U hcr i
  have hζ' : IsPrimitiveRoot ζ (P.PD K).p := hp.symm ▸ hζ
  obtain ⟨hρ, hγ⟩ := tie_γ _ (C.C K 1 LL hA.2.2).tie hχ hζ'
  exact (senPair _ T J i hinj hl' hJ b hb ζ hζ' (hρ i) _ (coords_of_lines _ T i g ζ _ hlines (hγ T hcr.1 i))
    1 1 (by simp) (by simp) 0 1 (by simp)).1 0 j' hj
end GlobalTheory.SenOperator
end
end
section
noncomputable section
namespace GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
theorem senOp_of_record : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL), GlobalTheory.WachUse.SenOp ((HW l).W K 1 LL hA.2.2) :=
  fun D HW F Cm l _ _ _ hA => senOp_of_lines (Cm l) hA (linesAt_of_record D HW F Cm l hA)
end GlobalTheory.SenOperator
end
end
section
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
noncomputable section
namespace GlobalTheory.WachQN
theorem qN_of_admitted : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
    tableLineDegreeTwo.admitted D HW F Cm → ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL),
      GlobalTheory.WachUse.QN ((HW l).W K 1 LL hA.2.2) := by
  intro D HW F Cm h l _ K LL hA
  have hI := invBasis_of_admitted D HW F h.2.2.2.2.2.2.2.2.1 l K LL hA
  have hS := GlobalTheory.SenOperator.senOp_of_record D HW F Cm l K LL hA
  exact ⟨hI, heights_of_admitted D HW F h.2.2.2.2.1 l K LL hA,
    GlobalTheory.WachRankOne.rankOne_of_senOp (D.locA l) (HW l) (F l) (Cm l) K LL hA hI hS,
    saturated_caseA D HW l K LL hA,
    GlobalTheory.WachUse.additive_of_caseA (D.locA l) (HW l) (F l) (Cm l) K LL hA, hS⟩
end GlobalTheory.WachQN
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), tableLineDegreeTwo.admitted D HW F Cm → ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hA : CaseA K LL), GlobalTheory.WachUse.QN ((HW l).W K 1 LL hA.2.2) := by
  first | exact @GlobalTheory.WachQN.qN_of_admitted | exact GlobalTheory.WachQN.qN_of_admitted | (intros; apply GlobalTheory.WachQN.qN_of_admitted <;> assumption)
