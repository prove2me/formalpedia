-- Prove2me | solution 1 for OV98.sharp_lower_finite_base_27_to_30
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:58:32.217559+00:00
-- url     : https://prove2.me/submissions/6a95c8e4-27d7-4549-9858-044ae179b159

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution :
    checkSharpLower 27 = true ∧ checkSharpLower 28 = true ∧
    checkSharpLower 29 = true ∧ checkSharpLower 30 = true := by
  decide
