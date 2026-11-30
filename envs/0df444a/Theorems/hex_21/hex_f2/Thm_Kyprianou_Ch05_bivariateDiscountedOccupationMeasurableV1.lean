-- Prove2me | Theorems.hex_21.hex_f2.Thm_Kyprianou_Ch05_bivariateDiscountedOccupationMeasurableV1
-- name    : Kyprianou.Ch05.bivariateDiscountedOccupationMeasurableV1
-- status  : Open
-- author  : @WillR
-- created : 2026-11-27T23:59:42.131398+00:00
-- url     : https://prove2.me/theorems/21f22efe-cc52-592b-a2bd-891869d7f708
-- title:
--   Measurability of discounted bivariate occupation integrals
-- statement:
--   The discounted nonnegative occupation integrals of a bivariate killed subordinator are almost everywhere measurable in time.
-- source:
--   Kyprianou (2006), Ch. 5, bivariate occupation identity.

import Mathlib
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateDiscountedOccupationMeasurableV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η dX dY : ℝ) (Pi : Measure (ℝ × ℝ))
    (h : Kyprianou.Ch05.IsKilledBivariateSubordinator P X Y death η dX dY Pi)
    (g : ℝ × ℝ → ENNReal) (hg : Measurable g) :
    AEMeasurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-η*t)) *
      ∫⁻ w, g (X t.toNNReal w,Y t.toNNReal w) ∂P) (volume.restrict (Ici (0 : ℝ))) := by sorry
