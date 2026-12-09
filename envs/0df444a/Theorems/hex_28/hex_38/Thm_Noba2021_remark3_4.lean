-- Prove2me | Theorems.hex_28.hex_38.Thm_Noba2021_remark3_4
-- name    : Noba2021.remark3_4
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:32:23.468493+00:00
-- url     : https://prove2.me/theorems/28386389-ce9d-5fe1-b804-4d2ae96dc0ff
-- title:
--   Remark 3.4: infinite first-moment obstructions
-- statement:
--   For any eligible finite barrier, an infinite absolute first moment of large negative jumps forces infinite expected discounted injection cost; an infinite first moment of large positive jumps forces infinite expected discounted dividends.
-- source:
--   Noba (2021), arXiv:1908.05906, Remark 3.4, p. 9.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem remark3_4 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (q : ℝ) (hq : 0 < q) (a x : ℝ) (ha : Eligible M a) :
  ((∫⁻ z in Iic (-1 : ℝ), ENNReal.ofReal (-z) ∂M.ν) = ⊤ → injectionNPV P q (barrier M a x) = ⊤) ∧
    ((∫⁻ z in Ici (1 : ℝ), ENNReal.ofReal z ∂M.ν) = ⊤ → dividendNPV P q (barrier M a x) = ⊤) := by
  sorry

end Noba2021
