-- Prove2me | solution 2 for QEC.Distillation.BK15.Recurrence.bk15_recurrence_denominator_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:01:28.314845+00:00
-- url     : https://prove2.me/submissions/99306888-e381-4018-863a-1f00fbdc6531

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
  first | positivity | exact Real.exp_pos _ | exact Real.pi_pos
