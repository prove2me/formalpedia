-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_epsilonFactor_eq_of_inducedFE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:38:45.768751+00:00
-- url     : https://prove2.me/submissions/97dad94d-755d-42aa-834c-6d87e7ec37b5

import Mathlib
import Definitions.hex_4f.hex_68.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFECoeff
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_16.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_GJLocalFEGamma
import Theorems.hex_ac.hex_89.Thm_GroundTheory_Automorphic_GodementJacquet_isGammaFactor_gammaFactor_of_inducedFE
import Theorems.hex_9f.hex_ae.Thm_GroundTheory_Automorphic_GodementJacquet_qs_one_sub
import Theorems.hex_68.hex_06.Thm_GroundTheory_Automorphic_GodementJacquet_dualSubst_algebraMap
import Theorems.hex_2f.hex_92.Thm_GroundTheory_Automorphic_GodementJacquet_dualSubst_mem_laurentSubalgebra
import Theorems.hex_5b.hex_93.Thm_GroundTheory_Automorphic_GodementJacquet_exists_eq_C_mul_X_pow_of_mem
import Theorems.hex_de.hex_7c.Thm_GroundTheory_Automorphic_GodementJacquet_exists_mem_zetaIdeal_contragredient
import Theorems.hex_8c.hex_81.Thm_GroundTheory_Automorphic_GodementJacquet_exists_mem_zetaIdeal_of_contragredient
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_75.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_LPolynomial_spec
import Theorems.hex_41.hex_05.Thm_GroundTheory_Automorphic_GodementJacquet_eval_div_algebraMap
import Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_37.hex_12.Thm_GroundTheory_Automorphic_Whittaker_isIrreducible_contragredient
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_6e.hex_3a.Thm_GroundTheory_Automorphic_isAdmissible_contragredient
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Measures GJMatrix Polynomial
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [NeZero n] [π.IsIrreducible] (hπ : IsAdmissible π)
    (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1)
    (hI : ∀ (β : Fin n → ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
      (σ : Representation ℂ (levi F n β) W), IsAdmissible σ → σ.IsIrreducible → IsCuspidal σ →
        ∃ γ, InducedFE F σ μ ψ γ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ k : ℤ, epsilonFactor F π ψ = RatFunc.C c * RatFunc.X ^ k ∧
      ∀ s : ℂ, (LPolynomial π).eval (qs F s) ≠ 0 →
        (LPolynomial (contragredient π)).eval (qs F (1 - s)) ≠ 0 →
          (gammaFactor F π ψ).eval (RingHom.id ℂ) (qs F s) * LFunction π s /
            LFunction (contragredient π) (1 - s) = c * qs F s ^ k := by
  have hγ := isGammaFactor_gammaFactor_of_inducedFE hπ μ hψ hψ1 hI
  have := Whittaker.isIrreducible_contragredient hπ
  have hπ' := isAdmissible_contragredient hπ
  obtain ⟨hP0, hP⟩ := LPolynomial_spec hπ μ
  obtain ⟨hP'0, hP'⟩ := LPolynomial_spec hπ' μ
  have hPpoly : LPolynomial π ≠ 0 := fun h => by
    rw [h, eval_zero] at hP0
    exact zero_ne_one hP0
  have hP'poly : LPolynomial (contragredient π) ≠ 0 := fun h => by
    rw [h, eval_zero] at hP'0
    exact zero_ne_one hP'0
  have hPne : algebraMap ℂ[X] (RatFunc ℂ) (LPolynomial π) ≠ 0 := RatFunc.algebraMap_ne_zero hPpoly
  have hθne : dualSubst F (algebraMap ℂ[X] (RatFunc ℂ) (LPolynomial (contragredient π))) ≠ 0 := by
    rw [dualSubst_algebraMap]
    exact aeval_dualVar_ne_zero hP'poly

  obtain ⟨R', hR'mem, hR'⟩ := exists_mem_zetaIdeal_contragredient hπ hψ hψ1 hγ
    ((hP _).2 ⟨1, one_mem _, rfl⟩)
  obtain ⟨L₁, hL₁, rfl⟩ := (hP' R').1 hR'mem
  have hε1 : epsilonFactor F π ψ = dualSubst F L₁ := by
    rw [map_div₀] at hR'
    rw [epsilonFactor]
    field_simp
    field_simp at hR'
    rw [hR']

  obtain ⟨R, hRmem, hR⟩ := exists_mem_zetaIdeal_of_contragredient hπ hψ hψ1 hγ
    ((hP' _).2 ⟨1, one_mem _, rfl⟩)
  obtain ⟨L₂, hL₂, rfl⟩ := (hP R).1 hRmem
  have hγne : gammaFactor F π ψ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, map_div₀, map_one] at hR
    exact one_div_ne_zero hθne hR
  have hε2 : (epsilonFactor F π ψ)⁻¹ = L₂ := by
    rw [map_div₀, map_one] at hR
    rw [epsilonFactor]
    field_simp
    field_simp at hR
    rw [hR]
    ring
  have hεne : epsilonFactor F π ψ ≠ 0 := by
    rw [epsilonFactor]
    exact div_ne_zero (mul_ne_zero hγne hθne) hPne
  obtain ⟨r, i, a, hr, hεeq⟩ := exists_eq_C_mul_X_pow_of_mem
    (hε1 ▸ dualSubst_mem_laurentSubalgebra hL₁) (hε2 ▸ hL₂) hεne
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨r, hr, (i : ℤ) - a, ?_, fun s hPs hP's => ?_⟩
  · rw [hεeq, map_mul, RatFunc.algebraMap_C, map_pow, map_pow, RatFunc.algebraMap_X,
      zpow_sub₀ hX, zpow_natCast, zpow_natCast, mul_div_assoc]
  · have hx : qs F s ≠ 0 := qs_ne_zero s
    have hθ : dualSubst F (algebraMap ℂ[X] (RatFunc ℂ) (LPolynomial (contragredient π))) =
        algebraMap ℂ[X] (RatFunc ℂ) (dualPoly F (LPolynomial (contragredient π))) /
          algebraMap ℂ[X] (RatFunc ℂ) (X ^ (LPolynomial (contragredient π)).natDegree) := by
      rw [dualSubst_algebraMap, aeval_dualVar]
    have hQ'ne : algebraMap ℂ[X] (RatFunc ℂ) (dualPoly F (LPolynomial (contragredient π))) ≠ 0 := by
      intro h
      apply hθne
      rw [hθ, h, zero_div]
    have hXa : algebraMap ℂ[X] (RatFunc ℂ) (X ^ a) ≠ 0 := by
      rw [map_pow, RatFunc.algebraMap_X]
      exact pow_ne_zero _ hX
    have hXd : algebraMap ℂ[X] (RatFunc ℂ) (X ^ (LPolynomial (contragredient π)).natDegree) ≠ 0 := by
      rw [map_pow, RatFunc.algebraMap_X]
      exact pow_ne_zero _ hX
    have hγeq : gammaFactor F π ψ = algebraMap ℂ[X] (RatFunc ℂ)
        (C r * X ^ i * LPolynomial π * X ^ (LPolynomial (contragredient π)).natDegree) /
        algebraMap ℂ[X] (RatFunc ℂ) (X ^ a * dualPoly F (LPolynomial (contragredient π))) := by
      have h1 : gammaFactor F π ψ = epsilonFactor F π ψ * algebraMap ℂ[X] (RatFunc ℂ) (LPolynomial π) /
          dualSubst F (algebraMap ℂ[X] (RatFunc ℂ) (LPolynomial (contragredient π))) := by
        rw [epsilonFactor]
        field_simp
      rw [h1, hεeq, hθ]
      simp only [map_mul]
      field_simp
    have hQ'x : (dualPoly F (LPolynomial (contragredient π))).eval (qs F s) =
        qs F s ^ (LPolynomial (contragredient π)).natDegree *
          (LPolynomial (contragredient π)).eval (qs F (1 - s)) := by
      rw [qs_one_sub]
      exact eval_dualPoly _ hx
    have hden : (X ^ a * dualPoly F (LPolynomial (contragredient π))).eval (qs F s) ≠ 0 := by
      rw [eval_mul, eval_pow, eval_X, hQ'x]
      exact mul_ne_zero (pow_ne_zero _ hx) (mul_ne_zero (pow_ne_zero _ hx) hP's)
    rw [hγeq, eval_div_algebraMap _ _ hden]
    simp only [LFunction, eval_mul, eval_pow, eval_X, eval_C, hQ'x]
    rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]
    field_simp
end GroundTheory.Automorphic.GodementJacquet
