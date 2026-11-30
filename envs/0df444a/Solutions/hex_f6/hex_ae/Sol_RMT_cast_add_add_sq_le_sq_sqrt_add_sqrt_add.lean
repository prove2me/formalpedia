-- Prove2me | solution 1 for RMT.cast_add_add_sq_le_sq_sqrt_add_sqrt_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:44.063958+00:00
-- url     : https://prove2.me/submissions/1c7ad9b6-9d25-49d9-9e53-af2bd92217bf

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ((m + n : ℕ) : ℝ) + t ^ 2 ≤ (√(m : ℝ) + √(n : ℝ) + t) ^ 2 := by
  have hsqrt_m_sq : √(m : ℝ) ^ 2 = (m : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg m)
  have hsqrt_n_sq : √(n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg n)
  have hmn : 0 ≤ 2 * √(m : ℝ) * √(n : ℝ) := by positivity
  have hmt : 0 ≤ 2 * √(m : ℝ) * t := by positivity
  have hnt : 0 ≤ 2 * √(n : ℝ) * t := by positivity
  calc
    ((m + n : ℕ) : ℝ) + t ^ 2 = (m : ℝ) + (n : ℝ) + t ^ 2 := by
      norm_num [Nat.cast_add]
    _ ≤ (m : ℝ) + (n : ℝ) + t ^ 2 +
          (2 * √(m : ℝ) * √(n : ℝ) + 2 * √(m : ℝ) * t + 2 * √(n : ℝ) * t) := by
        nlinarith
    _ = (√(m : ℝ) + √(n : ℝ) + t) ^ 2 := by
        nlinarith [hsqrt_m_sq, hsqrt_n_sq]
end RMT
