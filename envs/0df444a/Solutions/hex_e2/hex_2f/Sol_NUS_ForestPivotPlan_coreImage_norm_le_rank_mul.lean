-- Prove2me | solution 1 for NUS.ForestPivotPlan.coreImage_norm_le_rank_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:07.771727+00:00
-- url     : https://prove2.me/submissions/d2eb553f-6e88-4978-9bfb-4e9e1d1b6ff0

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_e6.hex_3a.Thm_NUS_ForestPivotPlan_chosenRow_core_norm_le
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}
namespace NUS.ForestPivotPlan
theorem _root_.solution (plan : ForestPivotPlan st R) (hR : 0 ≤ R)
    (v : V) :
    (∑ c : C, |plan.coreImage v c|) ≤ (plan.rank (some v) : ℤ) * R := by
  classical
  generalize hk : plan.rank (some v) = k
  induction k using Nat.strong_induction_on generalizing v with
  | h k ih =>
      subst k
      cases hpar : plan.parent v with
      | none =>
          let vr : plan.Roots := ⟨v, hpar⟩
          have hc := plan.coreImage_of_root vr
          have hcv : plan.coreImage v = 0 := by simpa [vr] using hc
          simp [hcv]
          exact mul_nonneg (Int.natCast_nonneg _) hR
      | some y =>
          cases y with
          | none =>
              have hlt := plan.decreases v none hpar
              have hone : (1 : ℤ) ≤ (plan.rank (some v) : ℤ) := by
                exact_mod_cast (show 1 ≤ plan.rank (some v) by omega)
              calc
                (∑ c : C, |plan.coreImage v c|) =
                    ∑ c : C, |st.basis.repr
                      (Submodule.Quotient.mk (plan.chosenRow hpar)) (Sum.inl c)| := by
                        apply Finset.sum_congr rfl
                        intro c hc
                        rw [plan.coreImage_of_core_parent hpar c]
                        simp
                _ ≤ R := plan.chosenRow_core_norm_le hpar
                _ = (1 : ℤ) * R := by ring
                _ ≤ (plan.rank (some v) : ℤ) * R :=
                  mul_le_mul_of_nonneg_right hone hR
          | some w =>
              have hlt := plan.decreases v (some w) hpar
              have hi := ih (plan.rank (some w)) (by omega) w rfl
              have hrank : (plan.rank (some w) : ℤ) + 1 ≤
                  (plan.rank (some v) : ℤ) := by
                exact_mod_cast (show plan.rank (some w) + 1 ≤ plan.rank (some v) by omega)
              calc
                (∑ c : C, |plan.coreImage v c|) ≤
                    ∑ c : C, (|plan.coreImage w c| +
                      |st.basis.repr (Submodule.Quotient.mk
                        (plan.chosenRow hpar)) (Sum.inl c)|) := by
                          apply Finset.sum_le_sum
                          intro c hc
                          rw [plan.coreImage_of_live_parent hpar c]
                          exact abs_sub _ _
                _ = (∑ c : C, |plan.coreImage w c|) +
                    ∑ c : C, |st.basis.repr (Submodule.Quotient.mk
                      (plan.chosenRow hpar)) (Sum.inl c)| := by
                        rw [Finset.sum_add_distrib]
                _ ≤ (plan.rank (some w) : ℤ) * R + R :=
                  add_le_add hi (plan.chosenRow_core_norm_le hpar)
                _ = ((plan.rank (some w) : ℤ) + 1) * R := by ring
                _ ≤ (plan.rank (some v) : ℤ) * R :=
                  mul_le_mul_of_nonneg_right hrank hR
end NUS.ForestPivotPlan
