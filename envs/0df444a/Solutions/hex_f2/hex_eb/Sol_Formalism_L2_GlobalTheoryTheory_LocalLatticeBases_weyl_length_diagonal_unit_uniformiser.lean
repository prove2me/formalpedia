-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_length_diagonal_unit_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:29.588044+00:00
-- url     : https://prove2.me/submissions/a8b74943-dfb1-4f15-8bfc-b91f233a14ec

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Mathlib
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Theorems.hex_48.hex_6c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_homogeneous_basis
import Theorems.hex_20.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_weight_average
import Theorems.hex_b5.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_row_action_diagonal_homogeneous
import Theorems.hex_a6.hex_5a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_length_quotient_dvr_basis
import Theorems.hex_1b.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_basis_lin_indep_field
import Theorems.hex_c8.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weighted_homogeneous_map
import Theorems.hex_32.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_prod_update_pow_alt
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hν : Antitone ν) (K : Type) [Field K] [CharZero K] (O : Subring K)
    [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ) (u : Oˣ) (j : Fin r) (a : ℕ) :
    ∃ N : ℕ, Module.length O (bwA_span O hn ν ⧸ ((bwA_span O hn ν).map
        ((Formalism.GradedWeylDivisibility.rowAct K (Matrix.diagonal (Function.update 1 j (((u : O) * ϖ ^ a : O) : K)))).toLinearMap.restrictScalars O)).comap
          (bwA_span O hn ν).subtype) = N ∧
      r * N = a * Module.finrank ℤ (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) * ∑ c, Formalism.GradedWeylDivisibility.rowNu (r := r) ν c := by
  classical
  obtain ⟨ι, hι, b, μ, hh, hs, hc⟩ := weyl_homogeneous_basis hn ν hν
  set Λ := bwA_span O hn ν with hΛ
  set e : ι → MvPolynomial (Fin r × Fin n) K := fun i =>
    MvPolynomial.map (Int.castRingHom K) ((b i : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) : MvPolynomial (Fin r × Fin n) ℤ) with he
  have hliK : LinearIndependent K e := weyl_basis_lin_indep_field hn ν hν K b
  have hinjO : Function.Injective fun c : O => c • (1 : K) := by
    intro x y h; simpa using h
  have hliO : LinearIndependent O e := hliK.restrict_scalars hinjO
  have hspan : Submodule.span O (Set.range e) = Λ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨_, (b i).2, rfl⟩
    · rw [hΛ, bwA_span, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hxx : x = ∑ i, b.repr ⟨x, hx⟩ i • ((b i : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) : MvPolynomial (Fin r × Fin n) ℤ) := by
        have h1 := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at h1
        simp only [Submodule.coe_smul] at h1
        exact h1.symm
      rw [hxx, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      have : MvPolynomial.map (Int.castRingHom K) (b.repr ⟨x, hx⟩ i • ((b i : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) :
          MvPolynomial (Fin r × Fin n) ℤ)) = ((b.repr ⟨x, hx⟩ i : ℤ) : O) • e i := by
        rw [map_zsmul, Int.cast_smul_eq_zsmul]
      try dsimp only
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bS : Module.Basis ι O (Submodule.span O (Set.range e)) := Module.Basis.span hliO
  let bΛ : Module.Basis ι O Λ := bS.map (LinearEquiv.ofEq _ _ hspan)
  have hbΛ : ∀ i, ((bΛ i : Λ) : MvPolynomial (Fin r × Fin n) K) = e i := by
    intro i
    simp [bΛ, bS, Module.Basis.span_apply]
  set φ := (Formalism.GradedWeylDivisibility.rowAct K (Matrix.diagonal (Function.update 1 j (((u : O) * ϖ ^ a : O) : K)))).toLinearMap.restrictScalars O
  have hφe : ∀ i, φ (e i) = (((u : O) * ϖ ^ a) ^ μ i j : O) • e i := by
    intro i
    have hom := weighted_homogeneous_map (Int.castRingHom K) _ (μ i) (hh i)
    show Formalism.GradedWeylDivisibility.rowAct K _ (e i) = _
    rw [row_action_diagonal_homogeneous K _ (e i) (μ i) hom, prod_update_pow_alt]
    rw [Subring.smul_def]
    simp
  set W : Submodule O Λ := Submodule.span O (Set.range fun i => ((u : O) * ϖ ^ a) ^ μ i j • bΛ i) with hW
  have hWeq : W = Submodule.span O (Set.range fun i => ϖ ^ (a * μ i j) • bΛ i) := by
    rw [hW]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have : ((u : O) * ϖ ^ a) ^ μ i j • bΛ i = ((u : O) ^ μ i j) • (ϖ ^ (a * μ i j) • bΛ i) := by
        rw [smul_smul, mul_pow, ← pow_mul]
      try dsimp only
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have : ϖ ^ (a * μ i j) • bΛ i = (((u⁻¹ : Oˣ) : O) ^ μ i j) • (((u : O) * ϖ ^ a) ^ μ i j • bΛ i) := by
        rw [smul_smul, ← mul_pow, ← mul_assoc, Units.inv_mul, one_mul, ← pow_mul]
      try dsimp only
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmapW : W.map Λ.subtype = Λ.map φ := by
    rw [hW, Submodule.map_span]
    conv_rhs => rw [← hspan, Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      rw [hφe]
      simp [hbΛ]
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      rw [hφe]
      simp [hbΛ]
  have hcomap : (Λ.map φ).comap Λ.subtype = W := by
    rw [← hmapW, Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _)]
  refine ⟨∑ i, a * μ i j, ?_, ?_⟩
  · rw [hcomap, hWeq]
    exact length_quotient_dvr_basis O ϖ hϖ bΛ (fun i => a * μ i j)
  · have havg := weyl_weight_average hn ν hν μ hs hc j
    rw [Module.finrank_eq_card_basis b, ← Finset.mul_sum]
    calc r * (a * ∑ i, μ i j) = a * (r * ∑ i, μ i j) := by ring
      _ = _ := by rw [havg]; ring
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
