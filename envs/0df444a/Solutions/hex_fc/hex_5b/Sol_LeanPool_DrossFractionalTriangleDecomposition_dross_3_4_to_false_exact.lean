-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.dross_3_4_to_false_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:28:17.073122+00:00
-- url     : https://prove2.me/submissions/4fe8aed6-2234-49e3-82fa-d36f73531cd0

module
public import Definitions.hex_d1.hex_2c.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity
public import Mathlib.Tactic.Linarith
public import Definitions.hex_60.hex_f5.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactScalar

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (n m k cc wΔ T_A T_B δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hcc : 0 < cc)
    (hccrel : 2 * wΔ = cc * (3 * n * (1 - δ) - 3))
    (hn : 20 ≤ n)
    (hTA1 : (1 - 2 * δ) * n ≤ T_A) (hTA2 : T_A ≤ n)
    (hTB1 : (1 - 2 * δ) * n ≤ T_B)
    (mbound : 2 * m ≤ (1 - δ + 2 * δ ^ 2) * n ^ 2 + 4 + n - 6 * δ * n)
    (ineq3 : cc * (T_A * (T_A - δ * n) / 2 - k) < T_A * wΔ - 1)
    (ineq4 : cc * (T_B * (T_B - δ * n) / 2 - (m - k)) < 1 - T_B * wΔ) :
    False := by
  have hnpos : (0:ℝ) ≤ n := by linarith
  have hδn_le : δ * n ≤ n / 10 := by
    have := mul_le_mul_of_nonneg_right hδ1 hnpos; linarith
  have hn3 : 3 < (1 - 2 * δ) * n := by nlinarith
  have hAleft : 0 ≤ n - T_A := by linarith
  have hAright : 0 ≤ 2 * (1 - δ) * n - 3 - T_A := by nlinarith
  have hAprod : 0 ≤ (n - T_A) * (2 * (1 - δ) * n - 3 - T_A) := mul_nonneg hAleft hAright
  have hBleft : 0 ≤ T_B - (1 - 2 * δ) * n := by linarith
  have hBright : 0 ≤ T_B + (4 - 6 * δ) * n - 3 := by nlinarith
  have hBprod : 0 ≤ (T_B - (1 - 2 * δ) * n) * (T_B + (4 - 6 * δ) * n - 3) :=
    mul_nonneg hBleft hBright
  have hsum : cc * ((2 - 12 * δ + 12 * δ^2) * n^2 + 6 * δ * n - 2 * m) < 0 := by
    nlinarith [ineq3, ineq4, hAprod, hBprod]
  have height : (2 - 12 * δ + 12 * δ^2) * n^2 < 2 * m - 6 * δ * n := by
    nlinarith [mul_pos hcc (show 0 < 2 * m - 6 * δ * n - (2 - 12 * δ + 12 * δ^2) * n^2 by
      nlinarith [hsum])]
  have hnd : (0:ℝ) ≤ n * (1 - δ) - 1.2 := by nlinarith [hδn_le, hn]
  have h10δ : (0:ℝ) ≤ 1 - 10 * δ := by linarith
  have hfac : (0:ℝ) ≤ (1 - 10 * δ) * n * (n * (1 - δ) - 1.2) :=
    mul_nonneg (mul_nonneg h10δ hnpos) hnd
  have hclose : 4 + n - 12 * δ * n ≤ (1 - 11 * δ + 10 * δ^2) * n^2 := by
    nlinarith [hfac, hn]
  nlinarith [height, mbound, hclose]
end LeanPool.DrossFractionalTriangleDecomposition
