-- Prove2me | solution 2 for Auto.dot_le_of_prefix_sums
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:02:33.968582+00:00
-- url     : https://prove2.me/submissions/40ccbf78-4148-4743-b798-6b372ad232e8

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n : ℕ) (c x b : ℕ → ℝ)
    (hc : ∀ i, i < n - 1 → c (i + 1) ≤ c i)
    (hsum : ∑ i ∈ Finset.range n, x i = ∑ i ∈ Finset.range n, b i)
    (hpref : ∀ k, k ≤ n →
      ∑ i ∈ Finset.range k, x i ≤ ∑ i ∈ Finset.range k, b i) :
    ∑ i ∈ Finset.range n, c i * x i ≤ ∑ i ∈ Finset.range n, c i * b i := by
  have hcoeff : ∀ i ∈ Finset.range (n - 1), 0 ≤ c i - c (i + 1) := by
    intro i hi
    exact sub_nonneg.mpr (hc i (Finset.mem_range.mp hi))
  have hprefix : ∀ i ∈ Finset.range (n - 1),
      (c i - c (i + 1)) * (∑ j ∈ Finset.range (i + 1), x j) ≤
        (c i - c (i + 1)) * (∑ j ∈ Finset.range (i + 1), b j) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left (hpref (i + 1) ?_) (hcoeff i hi)
    exact Nat.succ_le_iff.mpr <|
      lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.sub_le n 1)
  have hprefixSum :
      ∑ i ∈ Finset.range (n - 1),
          (c i - c (i + 1)) * (∑ j ∈ Finset.range (i + 1), x j) ≤
        ∑ i ∈ Finset.range (n - 1),
          (c i - c (i + 1)) * (∑ j ∈ Finset.range (i + 1), b j) :=
    Finset.sum_le_sum fun i hi ↦ hprefix i hi
  have hneg (z : ℕ → ℝ) :
      -(∑ i ∈ Finset.range (n - 1),
          (c (i + 1) - c i) * (∑ j ∈ Finset.range (i + 1), z j)) =
        ∑ i ∈ Finset.range (n - 1),
          (c i - c (i + 1)) * (∑ j ∈ Finset.range (i + 1), z j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∑ i ∈ Finset.range n, c i • x i) ≤ ∑ i ∈ Finset.range n, c i • b i
  rw [Finset.sum_range_by_parts c x, Finset.sum_range_by_parts c b]
  rw [hsum]
  simp only [smul_eq_mul]
  rw [sub_eq_add_neg, sub_eq_add_neg, hneg x, hneg b]
  linarith
end Auto
