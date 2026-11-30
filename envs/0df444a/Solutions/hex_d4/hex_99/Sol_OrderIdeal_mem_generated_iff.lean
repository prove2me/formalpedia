-- Prove2me | solution 1 for OrderIdeal.mem_generated_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T10:28:30.939969+00:00
-- url     : https://prove2.me/submissions/b342bd9c-ecdc-4789-8cbc-ac0c21e37b35

module
public import Definitions.hex_6d.hex_a5.Def_LeanPool_OrderClosures_BanLat_Substructures_Sublattice
public import Definitions.hex_63.hex_db.Def_LeanPool_OrderClosures_BanLat_Normed
public import Definitions.hex_a6.hex_9f.Def_LeanPool_OrderClosures_BanLat_OrderUnit
public import Mathlib.Analysis.Normed.Group.Completeness
public import Definitions.hex_45.hex_70.Def_LeanPool_OrderClosures_BanLat_Substructures_Ideal
public import Theorems.hex_09.hex_c3.Thm_OrderIdeal_generated_le
public import Theorems.hex_de.hex_61.Thm_LLexpr_NormalForm_eval_add
public import Theorems.hex_ce.hex_97.Thm_LLexpr_NormalForm_eval_inf
public import Theorems.hex_78.hex_70.Thm_LLexpr_NormalForm_eval_negate
public import Theorems.hex_b1.hex_bb.Thm_LLexpr_NormalForm_eval_smul
public import Theorems.hex_0b.hex_e2.Thm_LLexpr_NormalForm_eval_sup
public import Theorems.hex_38.hex_72.Thm_LLexpr_NormalForm_eval_var
public import Theorems.hex_09.hex_62.Thm_LLexpr_NormalForm_eval_zero
public import Theorems.hex_cd.hex_ec.Thm_LLexpr_SupLinearCombination_eval_add
public import Theorems.hex_c3.hex_17.Thm_LLexpr_SupLinearCombination_eval_singleton
public import Theorems.hex_e5.hex_16.Thm_LLexpr_SupLinearCombination_eval_smul
public import Theorems.hex_fe.hex_3d.Thm_LLexpr_SupLinearCombination_eval_sup
public import Theorems.hex_79.hex_13.Thm_LLexpr_eval_add
public import Theorems.hex_92.hex_3d.Thm_LLexpr_eval_inf
public import Theorems.hex_fa.hex_7c.Thm_LLexpr_eval_reindexExpr
public import Theorems.hex_64.hex_40.Thm_LLexpr_eval_smul
public import Theorems.hex_55.hex_07.Thm_LLexpr_eval_sup
public import Theorems.hex_91.hex_66.Thm_LLexpr_eval_var
public import Theorems.hex_37.hex_d7.Thm_LLexpr_eval_zero
public import Theorems.hex_5f.hex_0f.Thm_LLexpr_normalize_eval
public import Theorems.hex_85.hex_37.Thm_VectorSublattice_abs_mem
public import Theorems.hex_50.hex_88.Thm_VectorSublattice_coe_toSubmodule
public import Theorems.hex_82.hex_e2.Thm_VectorSublattice_generated_le
public import Theorems.hex_3e.hex_e8.Thm_VectorSublattice_mem_bot
public import Theorems.hex_27.hex_28.Thm_VectorSublattice_mem_top
attribute [local simp] LLexpr.NormalForm.eval_add
attribute [local simp] LLexpr.NormalForm.eval_inf
attribute [local simp] LLexpr.NormalForm.eval_negate
attribute [local simp] LLexpr.NormalForm.eval_smul
attribute [local simp] LLexpr.NormalForm.eval_sup
attribute [local simp] LLexpr.NormalForm.eval_var
attribute [local simp] LLexpr.NormalForm.eval_zero
attribute [local simp] LLexpr.SupLinearCombination.eval_add
attribute [local simp] LLexpr.SupLinearCombination.eval_singleton
attribute [local simp] LLexpr.SupLinearCombination.eval_smul
attribute [local simp] LLexpr.SupLinearCombination.eval_sup
attribute [local simp] LLexpr.eval_add
attribute [local simp] LLexpr.eval_inf
attribute [local simp] LLexpr.eval_reindexExpr
attribute [local simp] LLexpr.eval_smul
attribute [local simp] LLexpr.eval_sup
attribute [local simp] LLexpr.eval_var
attribute [local simp] LLexpr.eval_zero
attribute [local simp] LLexpr.normalize_eval
attribute [local simp] VectorSublattice.coe_toSubmodule
attribute [local simp] VectorSublattice.mem_bot
attribute [local simp] VectorSublattice.mem_top



set_option autoImplicit true
@[expose] public section
public section
variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]
open OrderIdeal
variable (J : OrderIdeal X)
namespace OrderIdeal
theorem _root_.solution {s : Set X} {x : X} :
    x ∈ generated s ↔
      ∃ (t : Finset X) (c : X → ℝ),
        (∀ y ∈ t, y ∈ s) ∧ (∀ y ∈ t, 0 ≤ c y) ∧
          |x| ≤ ∑ y ∈ t, c y • |y| := by
  refine ⟨fun hx => ?_, ?_⟩
  · have h : generated s ≤ generatedAux s := by
      apply generated_le
      intro y hy
      exact ⟨{y}, fun _ => 1, by
              intro z hz; rw [Finset.mem_singleton] at hz; exact hz ▸ hy,
            by intros; exact zero_le_one,
            by simp⟩
    exact h hx
  · rintro ⟨t, c, hts, hc, hxle⟩
    refine (mem_sInf (S := {J : OrderIdeal X | s ⊆ (J : Set X)})).mpr fun J hJ => ?_
    have hsum : ∑ y ∈ t, c y • |y| ∈ J := by
      apply J.toSubmodule.sum_mem
      intro y hy
      exact J.toSubmodule.smul_mem _ (J.abs_mem (hJ (hts y hy)))
    exact J.mem_of_abs_mem (J.solid hsum (abs_nonneg _) hxle)
end OrderIdeal
