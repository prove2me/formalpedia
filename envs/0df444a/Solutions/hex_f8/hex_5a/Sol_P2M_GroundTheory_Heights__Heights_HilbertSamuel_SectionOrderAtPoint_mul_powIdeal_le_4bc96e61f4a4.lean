-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mul_powIdeal_le_4bc96e61f4a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:33:12.963134+00:00
-- url     : https://prove2.me/submissions/e1512a7a-6c4b-4c0d-bbab-4070d70987ff

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
universe v
variable {R : Type*} [CommRing R]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
theorem _root_.solution {W : Ideal R} {a b : R} {n : ℕ} (c : ℕ → R)
    (hrel : a ^ (n + 1) + ∑ j ∈ Finset.range (n + 1), c j * a ^ j * b ^ (n + 1 - j) ∈ W) :
    Ideal.span {a} * powIdeal a b n ≤ W ⊔ Ideal.span {b} * powIdeal a b n := by
  rw [Ideal.span_singleton_mul_le_iff]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hx
    by_cases hin : i < n
    · refine Submodule.mem_sup_right (Ideal.mem_span_singleton_mul.mpr
        ⟨a ^ (i + 1) * b ^ (n - (i + 1)), Ideal.subset_span ⟨⟨i + 1, by omega⟩, rfl⟩, ?_⟩)
      have : n - i = (n - (i + 1)) + 1 := by omega
      simp only [this, pow_succ]
      ring
    · have hi' : i = n := by omega
      subst hi'
      have hsum : ∑ j ∈ Finset.range (i + 1), c j * a ^ j * b ^ (i + 1 - j) ∈
          Ideal.span {b} * powIdeal a b i := by
        refine Ideal.sum_mem _ fun j hj => ?_
        have hj' : j < i + 1 := Finset.mem_range.mp hj
        refine Ideal.mem_span_singleton_mul.mpr ⟨c j * (a ^ j * b ^ (i - j)),
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨j, hj'⟩, rfl⟩), ?_⟩
        have : i + 1 - j = (i - j) + 1 := by omega
        rw [this, pow_succ]
        ring
      have : a * (a ^ i * b ^ (i - i)) =
          (a ^ (i + 1) + ∑ j ∈ Finset.range (i + 1), c j * a ^ j * b ^ (i + 1 - j)) -
            ∑ j ∈ Finset.range (i + 1), c j * a ^ j * b ^ (i + 1 - j) := by
        simp only [Nat.sub_self, pow_zero, mul_one, add_sub_cancel_right, pow_succ]
        ring
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hrel) (Submodule.mem_sup_right hsum)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ r hx
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
