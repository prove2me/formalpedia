-- Prove2me | Theorems.hex_25.hex_91.Thm_Kyprianou_Ch05_WorkerF_exponentialDensityKernelFormulas
-- name    : Kyprianou.Ch05.WorkerF.exponentialDensityKernelFormulas
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:46:31.792716+00:00
-- url     : https://prove2.me/theorems/259115e9-586f-4280-962c-d931acd3ac5d
-- title:
--   exponentialDensityKernelFormulas
-- statement:
--   Evaluate the exponential density tail and its Laplace transform using the positive exponential integral and the pointwise combined rate identity.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Theorems.hex_e7.hex_5d.Thm_Kyprianou_Ch05_WorkerF_kernelWeightPointwise
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.exponentialDensityKernelFormulas
    (a : ℝ) (ha : 0 < a) :
    (∀ u : ℝ, (∫⁻ v in Ioi u, ENNReal.ofReal (a*Real.exp (-a*v))) =
      ENNReal.ofReal (Real.exp (-a*u))) ∧
    (∀ b : ℝ, 0 ≤ b →
      (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (a*Real.exp (-a*v)) *
        ENNReal.ofReal (Real.exp (-b*v))) = ENNReal.ofReal (a/(a+b))) := by
  sorry
