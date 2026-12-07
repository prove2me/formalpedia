-- Prove2me | solution 2 for SumProduct.mem_cubeSection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:39:53.921206+00:00
-- url     : https://prove2.me/submissions/08ff9a5c-e6a4-43d7-9e8f-6a5858167cfa

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_84.hex_4e.Def_SumProduct_CubeSection
set_option autoImplicit true
open MeasureTheory
open scoped Pointwise
open SumProduct
variable {ι : Type*} [Fintype ι]
theorem solution {r : ℝ} {y : ι → ℝ} :
    y ∈ cubeSection ι r ↔ (∀ i, |y i| ≤ r) ∧ |∑ i, y i| ≤ r := by 
  exact Iff.rfl
