-- Prove2me | solution 1 for OAI.TreeEdit.BinaryLower.CutAggregation.aggregate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T19:28:37.631978+00:00
-- url     : https://prove2.me/submissions/a6be7f79-c2c5-448e-8255-1156f44276bc

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/CutAggregation.lean:L42-L73
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.CutAggregation.aggregate. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool

-- ---- from OAI.Combinatorics.BinaryEdit.CutAggregation ----
namespace OAI

/-! Countable-coordinate aggregation in the finite cut representation. -/

noncomputable section

namespace TreeEdit.BinaryLower.CutAggregation

universe u v

lemma summable_L1_abs_sub (f g : TreeEdit.RealL1) :
    Summable (fun n : ℕ => |f n - g n|) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply,
    Real.norm_eq_abs] using (lp.memℓp (f - g)).summable (by simp)

lemma norm_L1_sub (f g : TreeEdit.RealL1) :
    ‖f - g‖ = ∑' n : ℕ, |f n - g n| := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, one_div_one, lp.coeFn_sub,
    Pi.sub_apply, Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (by simp) (f - g)

/-- A nontrivial cut weight is dominated by any coordinate distance across
that cut. This makes the countable grouping legitimate without a finite
support assumption on the image in ℓ₁. -/
lemma scalar_weight_le {S : Type u} {C : Type v} [Fintype C]
    (f : S → ℝ) (U : C → S → ℝ) (a : C → ℝ)
    (ha : ∀ c, 0 ≤ a c)
    (hrep : ∀ x y, |f x - f y| = ∑ c, a c * |U c x - U c y|)
    (c : C) (x y : S) (hxy : |U c x - U c y| = 1) :
    a c ≤ |f x - f y| := by
  classical
  rw [hrep]
  calc
    a c = a c * |U c x - U c y| := by rw [hxy, mul_one]
    _ ≤ ∑ k, a k * |U k x - U k y| :=
      Finset.single_le_sum (fun k _ => mul_nonneg (ha k) (abs_nonneg (U k x - U k y)))
        (Finset.mem_univ c)

/-- Countably many scalar decompositions combine into an actual finite cut
representation of a map into the full absolutely summable sequence space.
Null cuts are permitted, but their coordinate weights must vanish. -/
theorem aggregate {S : Type u} {C : Type v} [Fintype C]
    (F : S → TreeEdit.RealL1) (U : C → S → ℝ) (a : ℕ → C → ℝ)
    (ha : ∀ n c, 0 ≤ a n c)
    (hcut : ∀ c, (∀ n, a n c = 0) ∨ ∃ x y, |U c x - U c y| = 1)
    (hrep : ∀ n x y,
      |F x n - F y n| = ∑ c, a n c * |U c x - U c y|) :
    ∃ A : C → ℝ, (∀ c, 0 ≤ A c) ∧
      (∀ c, A c = ∑' n, a n c) ∧
      (∀ x y, ‖F x - F y‖ = ∑ c, A c * |U c x - U c y|) := by
  classical
  have hs : ∀ c, Summable (fun n => a n c) := by
    intro c
    rcases hcut c with hz | ⟨x, y, hxy⟩
    · simpa only [hz] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    · exact Summable.of_nonneg_of_le (fun n => ha n c)
        (fun n => scalar_weight_le (fun x => F x n) U (a n) (ha n) (hrep n) c x y hxy)
        (summable_L1_abs_sub (F x) (F y))
  refine ⟨fun c => ∑' n, a n c, ?_, fun _ => rfl, ?_⟩
  · intro c
    exact tsum_nonneg (fun n => ha n c)
  · intro x y
    rw [norm_L1_sub]
    simp_rw [hrep]
    rw [Summable.tsum_finsetSum]
    · apply Finset.sum_congr rfl
      intro c _
      exact (hs c).tsum_mul_right _
    · intro c _
      exact (hs c).mul_right _

end TreeEdit.BinaryLower.CutAggregation

end

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.CutAggregation


theorem solution.{u,v} : type_of% @_root_.OAI.TreeEdit.BinaryLower.CutAggregation.aggregate.{u,v} := @_root_.OAI.TreeEdit.BinaryLower.CutAggregation.aggregate.{u,v}
