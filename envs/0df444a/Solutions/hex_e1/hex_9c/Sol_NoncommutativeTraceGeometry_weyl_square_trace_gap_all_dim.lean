-- Prove2me | solution 1 for NoncommutativeTraceGeometry.weyl_square_trace_gap_all_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:20:35.700882+00:00
-- url     : https://prove2.me/submissions/1279e80a-283c-4e8e-8308-973c066df90d

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_bc.hex_e0.Thm_NoncommutativeTraceGeometry_weyl_e2_sum_expansion_list

open NoncommutativeTraceGeometry

theorem solution
    (sigmas lambdas : List Int) (commSq : Int)
    (hComm : 2 * (sumSqInt sigmas - sumSqInt lambdas) = commSq)
    (hWeyl : elemSym2 lambdas ≤ elemSym2 sigmas) :
    2 * ((sumInt sigmas) ^ 2 - (sumInt lambdas) ^ 2)
      = commSq + 4 * (elemSym2 sigmas - elemSym2 lambdas) ∧
    commSq ≤ 2 * ((sumInt sigmas) ^ 2 - (sumInt lambdas) ^ 2) := by
  have hSig := weyl_e2_sum_expansion_list sigmas
  have hLam := weyl_e2_sum_expansion_list lambdas
  omega
