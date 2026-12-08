-- Prove2me | solution 3 for SumProduct.mem_cubeSection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:21:53.526478+00:00
-- url     : https://prove2.me/submissions/f10f4e8e-27cc-4b7c-bee8-5ba53e6509b6

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_84.hex_4e.Def_SumProduct_CubeSection
set_option autoImplicit true
open MeasureTheory
open scoped Pointwise
open SumProduct
variable {ι : Type*} [Fintype ι]
theorem solution {r : ℝ} {y : ι → ℝ} :
    y ∈ cubeSection ι r ↔ (∀ i, |y i| ≤ r) ∧ |∑ i, y i| ≤ r := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold cubeSection; first | tauto | simp_all | grind | aesop)
