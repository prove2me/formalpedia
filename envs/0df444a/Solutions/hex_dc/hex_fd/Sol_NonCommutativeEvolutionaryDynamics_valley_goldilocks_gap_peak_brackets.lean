-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.valley_goldilocks_gap_peak_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:52:46.009249+00:00
-- url     : https://prove2.me/submissions/bee724ed-9fa3-405e-ab6b-b39dac67c8fc

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution :
    Qv_goldilocks 354 100 < 0 ∧
    0 < Qv_goldilocks 355 100 ∧
    0 < Qv_goldilocks 127 100 ∧
    Qv_goldilocks 128 100 < 0 ∧
    Qv_goldilocks 67 100 < 0 ∧
    0 < Qv_goldilocks 68 100 ∧
    0 < Qv_goldilocks 41 100 ∧
    Qv_goldilocks 42 100 < 0 ∧
    354 - 128 = 226 ∧
    226 > 200 ∧
    600 - (354 + 127 + 67 + 41) = 11 ∧
    169 - 100 < 2 * 35 := by
  decide
