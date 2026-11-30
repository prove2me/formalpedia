-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.norm_infAt_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:52.04599+00:00
-- url     : https://prove2.me/submissions/575b34fe-f14f-4803-8c25-66aca9926cf9

import Mathlib
import Definitions.hex_bb.hex_94.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Counting
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_96.hex_af.Thm_GroundTheory_Automorphic_Reduction_infAt_diagUnits_posIdele
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Automorphic_Reduction_infAt_mul
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_8d.hex_b0.Thm_GroundTheory_Automorphic_Reduction_norm_posRealToUnits
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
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
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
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
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (w : InfinitePlace K) (b q : AdelicGLn.AdelicGL K n) (ρ : Fin n → ℝ)
    (hρ : ∀ i, 0 < ρ i) {β₁ β₂ β₃ L : ℝ}
    (h1 : ∀ i j, ‖(infAt w b : Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ β₁)
    (h2 : ∀ i j, ‖(infAt w q : Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ β₂)
    (h3 : ∀ i j, ‖(((infAt w b)⁻¹ : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion)
      i j‖ ≤ β₃)
    (hL : ∀ l m, ρ l / ρ m ≤ L) (hβ₁ : 0 ≤ β₁) (i j : Fin n) :
    ‖(infAt w (b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * q *
      (diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)))⁻¹ * b⁻¹) :
        Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤ (n : ℝ) ^ 2 * (β₁ * (L * β₂) * β₃) := by
  set d : Fin n → w.Completion := fun l =>
    ((GroundTheory.Global.posRealToUnits w ⟨ρ l ^ w.mult, pow_pos (hρ l) _⟩ : (w.Completion)ˣ) :
      w.Completion) with hd_def
  set d' : Fin n → w.Completion := fun l =>
    (((GroundTheory.Global.posRealToUnits w ⟨ρ l ^ w.mult, pow_pos (hρ l) _⟩)⁻¹ : (w.Completion)ˣ) :
      w.Completion) with hd'_def
  have hd : ∀ l, ‖d l‖ = ρ l := fun l => norm_posRealToUnits w (hρ l)
  have hd' : ∀ l, ‖d' l‖ = (ρ l)⁻¹ := fun l => by
    simp only [d', Units.val_inv_eq_inv_val, norm_inv]
    rw [norm_posRealToUnits w (hρ l)]
  set B := (infAt w b : Matrix (Fin n) (Fin n) w.Completion)
  set B' := (((infAt w b)⁻¹ : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion)
  set Qm := (infAt w q : Matrix (Fin n) (Fin n) w.Completion)
  have hmat : (infAt w (b * diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)) * q *
      (diagUnits n (fun i => posIdele (K := K) (ρ i) (hρ i)))⁻¹ * b⁻¹) :
        Matrix (Fin n) (Fin n) w.Completion) = B * (diagonal d * Qm * diagonal d') * B' := by
    rw [infAt_mul, infAt_mul, infAt_mul, infAt_mul, infAt_inv w (diagUnits n _), infAt_inv w b,
      infAt_diagUnits_posIdele, ← map_inv (diagUnits n)]
    simp only [Units.val_mul, coe_diagUnits, Pi.inv_apply, mul_assoc]
    rfl
  have hE : ∀ l m, (diagonal d * Qm * diagonal d') l m = d l * Qm l m * d' m := by
    intro l m
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hEn : ∀ l m, ‖(diagonal d * Qm * diagonal d') l m‖ ≤ L * β₂ := by
    intro l m
    rw [hE, norm_mul, norm_mul, hd, hd']
    calc ρ l * ‖Qm l m‖ * (ρ m)⁻¹ = ρ l / ρ m * ‖Qm l m‖ := by ring
      _ ≤ L * β₂ := mul_le_mul (hL l m) (h2 l m) (norm_nonneg _)
          ((div_pos (hρ l) (hρ m)).le.trans (hL l m))
  rw [hmat, Matrix.mul_apply]
  calc ‖∑ m, (B * (diagonal d * Qm * diagonal d')) i m * B' m j‖
      ≤ ∑ m : Fin n, ∑ l : Fin n, β₁ * (L * β₂) * β₃ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_mul, Matrix.mul_apply]
        have hterm : ∀ l, ‖B i l * (diagonal d * Qm * diagonal d') l m‖ ≤ β₁ * (L * β₂) := by
          intro l
          rw [norm_mul]
          exact mul_le_mul (h1 i l) (hEn l m) (norm_nonneg _) hβ₁
        have hnn : ∀ l, 0 ≤ β₁ * (L * β₂) := fun l => (norm_nonneg _).trans (hterm l)
        calc ‖∑ l, B i l * (diagonal d * Qm * diagonal d') l m‖ * ‖B' m j‖
            ≤ (∑ l : Fin n, β₁ * (L * β₂)) * β₃ :=
              mul_le_mul ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm l)) (h3 m j)
                (norm_nonneg _) (Finset.sum_nonneg fun l _ => hnn l)
          _ = ∑ l : Fin n, β₁ * (L * β₂) * β₃ := Finset.sum_mul _ _ _
    _ = (n : ℝ) ^ 2 * (β₁ * (L * β₂) * β₃) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
end GroundTheory.Automorphic.CuspidalSpectrum
