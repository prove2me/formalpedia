-- Prove2me | solution 3 for QEC.Distillation.BK15.Recurrence.bk15_recurrence_denominator_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:21:24.585083+00:00
-- url     : https://prove2.me/submissions/5fdc397a-75aa-4127-83df-902798b3584d

import Definitions.hex_a8.hex_f9.Def_QEC_Distillation_FifteenQubitH_Protocol
import Definitions.hex_87.hex_4f.Def_QEC_Distillation_FifteenQubitH_Recurrence
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK15
open QEC.Distillation.BK15.Recurrence
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open NoisyInput Protocol
open scoped BigOperators TensorProduct
theorem solution (epsilon : BK15Epsilon) :
    0 < 1 + 15 * bk15_r epsilon ^ 8 := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold bk15_r; try unfold epsilon; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
