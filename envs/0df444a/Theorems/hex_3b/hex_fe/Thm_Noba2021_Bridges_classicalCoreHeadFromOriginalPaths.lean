-- Prove2me | Theorems.hex_3b.hex_fe.Thm_Noba2021_Bridges_classicalCoreHeadFromOriginalPaths
-- name    : Noba2021.Bridges.classicalCoreHeadFromOriginalPaths
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:12:26.89367+00:00
-- url     : https://prove2.me/theorems/3bfe118c-82a8-54a6-a984-f3cb271507a3
-- title:
--   Completed and original core heads agree
-- statement:
--   Use the same almost-sure competing exits on the completed spectrally negative core.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_ed.hex_e5.Thm_Noba2021_Bridges_measurableIntegralCompletion
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.classicalCoreHeadFromOriginalPaths {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (N : SpectrallyNegativeLevy P.completion F) (hN : ∀ᵐ w ∂P.completion, ∀ t,N.X t w=Y w t)
    (a q x : ℝ) (hq : 0 < q)
    (U D : Ω → WithTop ℝ≥0)
    (hUD : ∀ᵐ w ∂P, U w=firstAbove (fun t (_ : Unit) => x+Y w t) a () ∧
      D w=firstBelow (fun t (_ : Unit) => x+Y w t) 0 ())
    (hU : Measurable U) (hD : Measurable D)
    (i : Bool) :
    let V (u d : WithTop ℝ≥0) := if i then (if u < d then disc q u else 0)
      else (if d < u then disc q d else 0)
    (∫ w,V (U w) (D w) ∂P)=
      ∫ ω,V (firstAbove (fun t w => x+N.X t w) a ω) (firstBelow (fun t w => x+N.X t w) 0 ω) ∂P.completion := by sorry
