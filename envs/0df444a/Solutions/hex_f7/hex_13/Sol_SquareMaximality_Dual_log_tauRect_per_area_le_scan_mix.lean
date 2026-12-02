-- Prove2me | solution 1 for SquareMaximality.Dual.log_tauRect_per_area_le_scan_mix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:16:50.231174+00:00
-- url     : https://prove2.me/submissions/23ebd114-708e-44c4-84a8-53c8180234c2

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
import Theorems.hex_38.hex_74.Thm_SquareMaximality_Dual_one_le_of_squareScanMultiplierUpperBound
import Theorems.hex_6a.hex_07.Thm_SquareMaximality_Dual_tauRect_le_scan_product
import Theorems.hex_94.hex_3c.Thm_SquareMaximality_tauRect_pos


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Filter
open scoped Topology BigOperators
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (z : Boundary.LatticePoint) {X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) {M : ℝ}
    (hfour : SquarePrefixMultiplierUpperBound 4)
    (hscan : SquareScanMultiplierUpperBound z X Y hx hy M)
    {n : ℕ} (hX : X ≤ n) (hY : Y ≤ n) :
    Real.log (tauRect n n : ℝ) / ((n : ℝ) ^ 2) ≤
      (((n - X + 1) * (n - Y + 1) : ℕ) : ℝ) / ((n : ℝ) ^ 2) *
          Real.log M +
      (((n * n - (n - X + 1) * (n - Y + 1) : ℕ) : ℝ) /
          ((n : ℝ) ^ 2)) * Real.log 4 := by
  have hn : 0 < n := by omega
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one
    (one_le_of_squareScanMultiplierUpperBound z hx hy hscan)
  have htau : (0 : ℝ) < tauRect n n := by
    exact_mod_cast tauRect_pos hn hn
  have hfinite := tauRect_le_scan_product z hx hy hfour hscan hX hY
  have hlog := Real.log_le_log htau hfinite
  rw [Real.log_mul
      (pow_ne_zero _ hM.ne') (pow_ne_zero _ (by norm_num : (4 : ℝ) ≠ 0)),
    Real.log_pow, Real.log_pow] at hlog
  have hnSq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  calc
    Real.log (tauRect n n : ℝ) / ((n : ℝ) ^ 2) ≤
        ((((n - X + 1) * (n - Y + 1) : ℕ) : ℝ) * Real.log M +
          ((n * n - (n - X + 1) * (n - Y + 1) : ℕ) : ℝ) *
            Real.log 4) / ((n : ℝ) ^ 2) :=
      (div_le_div_iff_of_pos_right hnSq).mpr hlog
    _ = (((n - X + 1) * (n - Y + 1) : ℕ) : ℝ) /
          ((n : ℝ) ^ 2) * Real.log M +
        (((n * n - (n - X + 1) * (n - Y + 1) : ℕ) : ℝ) /
          ((n : ℝ) ^ 2)) * Real.log 4 := by ring
end SquareMaximality.Dual
