-- Prove2me | solution 2 for NRR.EMP.normalizeWeight_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:10.17446+00:00
-- url     : https://prove2.me/submissions/6faf5705-a23c-4be6-ad9c-0493477d4fe9

import Mathlib
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
set_option autoImplicit true
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution (w : Fin n → ℝ) (i : Fin n) :
    normalizeWeight w i = w i - EMP.weightMean w := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold normalizeWeight; try unfold EMP.weightMean; first | rfl | simp_all | ring | omega | grind | aesop)
