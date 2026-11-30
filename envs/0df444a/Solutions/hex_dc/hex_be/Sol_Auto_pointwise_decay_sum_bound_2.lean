-- Prove2me | solution 2 for Auto.pointwise_decay_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:02:14.627158+00:00
-- url     : https://prove2.me/submissions/d8506282-2bae-4bb4-ad3d-e8b8c43aa95c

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
public import Theorems.hex_de.hex_ad.Thm_Auto_pseries_le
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
theorem _root_.solution {J : ℕ} {d : Fin J → ℝ}
    {C r r0 : ℝ} (hC : 0 ≤ C) (hr0 : 0 < r0) (hr : r0 < r)
    (hd : ∀ i, 0 ≤ d i)
    (hpoint : ∀ i, d i ≤ C * ((i.val + 1 : ℕ) : ℝ) ^ (-1 / r0)) :
    (∑ i, (d i) ^ r) ≤ C ^ r * (r / (r - r0)) := by
  let p : ℝ := r / r0
  have hp : 1 < p := by
    dsimp [p]
    rw [lt_div_iff₀ hr0]
    linarith
  have hrnonneg : 0 ≤ r := by linarith
  have hterm (i : Fin J) :
      (d i) ^ r ≤ C ^ r * ((i.val + 1 : ℕ) : ℝ) ^ (-p) := by
    calc
      (d i) ^ r ≤ (C * ((i.val + 1 : ℕ) : ℝ) ^ (-1 / r0)) ^ r := by
        exact Real.rpow_le_rpow (hd i) (hpoint i) hrnonneg
      _ = C ^ r * ((((i.val + 1 : ℕ) : ℝ) ^ (-1 / r0)) ^ r) := by
        rw [Real.mul_rpow hC]
        exact Real.rpow_nonneg (by positivity) _
      _ = C ^ r * ((i.val + 1 : ℕ) : ℝ) ^ (-p) := by
        congr 1
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        dsimp [p]
        field_simp
  calc
    (∑ i, (d i) ^ r) ≤ ∑ i : Fin J, C ^ r * ((i.val + 1 : ℕ) : ℝ) ^ (-p) := by
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    _ = C ^ r * (∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p)) := by
      calc
        (∑ i : Fin J, C ^ r * ((i.val + 1 : ℕ) : ℝ) ^ (-p)) =
            ∑ i ∈ Finset.range J, if h : i < J then
              C ^ r * ((i + 1 : ℕ) : ℝ) ^ (-p) else 0 :=
          Finset.sum_fin_eq_sum_range (c := fun i : Fin J ↦
            C ^ r * ((i.val + 1 : ℕ) : ℝ) ^ (-p))
        _ = ∑ i ∈ Finset.range J, C ^ r * ((i + 1 : ℕ) : ℝ) ^ (-p) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [Finset.mem_range.mp hi]
        _ = C ^ r * (∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p)) := by
          rw [Finset.mul_sum]
    _ ≤ C ^ r * (p / (p - 1)) := by
      exact mul_le_mul_of_nonneg_left (pseries_le hp J) (Real.rpow_nonneg hC _)
    _ = C ^ r * (r / (r - r0)) := by
      congr 1
      dsimp [p]
      field_simp
end Auto
