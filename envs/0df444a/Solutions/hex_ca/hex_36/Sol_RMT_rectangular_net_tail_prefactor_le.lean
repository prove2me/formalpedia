-- Prove2me | solution 1 for RMT.rectangular_net_tail_prefactor_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:21.864908+00:00
-- url     : https://prove2.me/submissions/fcfa83d1-2e46-49f1-adb3-c6626a0858fc

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_a9.hex_e8.Thm_RMT_seventeen_pow_le_exp_seventeen_mul
import Theorems.hex_f6.hex_ae.Thm_RMT_cast_add_add_sq_le_sq_sqrt_add_sqrt_add
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} {K t : ℝ}
    (hK : 0 < K) (ht : 0 < t) :
    2 * 17 ^ (m + n) *
        exp (-(12 * K * (√(m : ℝ) + √(n : ℝ) + t)) ^ 2 / (8 * K ^ 2)) ≤
      2 * exp (-(t ^ 2)) := by
  let S : ℝ := √(m : ℝ) + √(n : ℝ) + t
  have hKsq : K ^ 2 ≠ 0 := pow_ne_zero 2 hK.ne'
  have hexponent :
      -(12 * K * S) ^ 2 / (8 * K ^ 2) = -(18 * S ^ 2) := by
    field_simp [hKsq]
    ring
  have hSsq : ((m + n : ℕ) : ℝ) + t ^ 2 ≤ S ^ 2 := by
    simpa [S] using
      cast_add_add_sq_le_sq_sqrt_add_sqrt_add (m := m) (n := n) (t := t) ht.le
  have harg : 17 * ((m + n : ℕ) : ℝ) - 18 * S ^ 2 ≤ -(t ^ 2) := by
    have hd : 0 ≤ ((m + n : ℕ) : ℝ) := Nat.cast_nonneg _
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have hnet :
      (17 : ℝ) ^ (m + n) * exp (-(18 * S ^ 2)) ≤ exp (-(t ^ 2)) := by
    calc
      (17 : ℝ) ^ (m + n) * exp (-(18 * S ^ 2))
          ≤ exp (17 * ((m + n : ℕ) : ℝ)) * exp (-(18 * S ^ 2)) := by
            exact mul_le_mul_of_nonneg_right
              (seventeen_pow_le_exp_seventeen_mul (m + n)) (le_of_lt (exp_pos _))
      _ = exp (17 * ((m + n : ℕ) : ℝ) - 18 * S ^ 2) := by
            rw [← exp_add]
            ring_nf
      _ ≤ exp (-(t ^ 2)) := exp_le_exp.mpr harg
  calc
    2 * 17 ^ (m + n) * exp (-(12 * K * S) ^ 2 / (8 * K ^ 2))
        = 2 * ((17 : ℝ) ^ (m + n) * exp (-(18 * S ^ 2))) := by
          rw [hexponent]
          ring
    _ ≤ 2 * exp (-(t ^ 2)) :=
          mul_le_mul_of_nonneg_left hnet (by norm_num : (0 : ℝ) ≤ 2)
end RMT
