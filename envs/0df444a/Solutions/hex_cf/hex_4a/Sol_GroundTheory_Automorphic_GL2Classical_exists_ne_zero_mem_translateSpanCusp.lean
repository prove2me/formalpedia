-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.exists_ne_zero_mem_translateSpanCusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:35:02.492752+00:00
-- url     : https://prove2.me/submissions/1c492cb8-1b6b-40bf-85b7-29e7ae8127a3

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_24.hex_e7.Thm_GroundTheory_Automorphic_GL2Classical_IsGKFStable_cuspOp_mem
import Theorems.hex_55.hex_73.Thm_GroundTheory_Automorphic_GL2Classical_Jop_Rop
import Theorems.hex_74.hex_13.Thm_GroundTheory_Automorphic_GL2Classical_Lop_Rop
import Theorems.hex_20.hex_c5.Thm_GroundTheory_Automorphic_GL2Classical_negJop_Lop
import Theorems.hex_b6.hex_69.Thm_GroundTheory_Automorphic_GL2Classical_Rop_Lop
import Theorems.hex_9c.hex_f7.Thm_GroundTheory_Automorphic_GL2Classical_Lop_T
import Theorems.hex_a2.hex_94.Thm_GroundTheory_Automorphic_GL2Classical_Jop_T
import Theorems.hex_70.hex_5b.Thm_GroundTheory_Automorphic_GL2Classical_Rop_reflSpan
import Theorems.hex_43.hex_7c.Thm_GroundTheory_Automorphic_GL2Classical_negJop_reflSpan
import Theorems.hex_52.hex_16.Thm_GroundTheory_Automorphic_GL2Classical_Jop_weightPiece
import Theorems.hex_f5.hex_30.Thm_GroundTheory_Automorphic_GL2Classical_weightEig_injective
import Theorems.hex_a7.hex_97.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_inv_apply_f1d5c476b531
import Theorems.hex_bf.hex_48.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_refl_reflSpan_8a9011609dbc
import Theorems.hex_23.hex_3f.Thm_GroundTheory_Automorphic_GL2Classical_exists_isRefl_of_mem_reflSpan
import Theorems.hex_1a.hex_03.Thm_GroundTheory_Automorphic_GL2Classical_IsGKFStable_cuspOp_pow_mem
import Theorems.hex_1f.hex_f6.Thm_GroundTheory_Automorphic_GL2Classical_L_pow_R_pow_apply
import Theorems.hex_3e.hex_1a.Thm_GroundTheory_Automorphic_GL2Classical_mem_of_sum_mem_of_eigen
import Theorems.hex_25.hex_d3.Thm_GroundTheory_Automorphic_GL2Classical_prod_ne_zero_of_pos
import Theorems.hex_0c.hex_63.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sum
import Theorems.hex_c1.hex_3f.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sum
import Theorems.hex_1f.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (hk : 0 < k) {W : Submodule ℂ (cuspForms ℚ 2)}
    (hW : IsGKFStable W) (hWV : W ≤ weightSpan f) (hW0 : W ≠ ⊥) :
    ∃ t ∈ translateSpanCusp f, t ≠ 0 ∧ t ∈ W := by
  classical
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  obtain ⟨F, hF, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp (weightPiece f) w).1 (hWV hwW)
  have hJW : ∀ v ∈ W, Jop v ∈ W := fun v hv => hW.cuspOp_mem rotMat hv
  have hcomp := mem_of_sum_mem_of_eigen hJW F.support F (weightEig k)
    (fun i _ => Jop_weightPiece f (hF i)) ((weightEig_injective hk).injOn)
    (by rw [← hsum] at hwW; exact hwW)
  obtain ⟨i, hi⟩ : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hw0
    rw [← hsum, Finsupp.sum, he, Finset.sum_empty]
  have hFiW := hcomp i hi
  have hFi0 : F i ≠ 0 := Finsupp.mem_support_iff.1 hi
  rcases i with j | j
  · have hFj : F (Sum.inl j) ∈ (translateSpanCusp f).map (Rop ^ j) := hF (Sum.inl j)
    obtain ⟨t, ht, hte⟩ := hFj
    rw [← hte] at hFiW hFi0
    have h1 := L_pow_R_pow_apply Jop_Rop Lop_Rop (Jop_T f ht) (Lop_T f ht) j
    have hc := prod_ne_zero_of_pos hk j
    have ht0 : t ≠ 0 := fun h => hFi0 (by rw [h, map_zero])
    refine ⟨t, ht, ht0, ?_⟩
    have h2 := hW.cuspOp_pow_mem lowerMat j hFiW
    rw [h1] at h2
    have h3 := Submodule.smul_mem W (∏ m ∈ Finset.range j, (4 * I * (m + 1) * (I * k + I * m)))⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
  · have hFj : F (Sum.inr j) ∈ (reflSpan f).map (Lop ^ j) := hF (Sum.inr j)
    obtain ⟨s, hs, hse⟩ := hFj
    rw [← hse] at hFiW hFi0
    have h1 := L_pow_R_pow_apply negJop_Lop Rop_Lop (negJop_reflSpan f hs) (Rop_reflSpan f hs) j
    have hc := prod_ne_zero_of_pos hk j
    have hs0 : s ≠ 0 := fun h => hFi0 (by rw [h, map_zero])
    have h2 := hW.cuspOp_pow_mem raiseMat j hFiW
    rw [h1] at h2
    have h3 := Submodule.smul_mem W (∏ m ∈ Finset.range j, (4 * I * (m + 1) * (I * k + I * m)))⁻¹ h2
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
    obtain ⟨y, hy⟩ := exists_isRefl_of_mem_reflSpan f hs hs0
    refine ⟨σc y s, σc_refl_reflSpan f hy hs, fun h => hs0 ?_, hW.2.1 y s h3⟩
    rw [← σc_inv_apply y s, h, map_zero]
end GroundTheory.Automorphic.GL2Classical
