-- Prove2me | solution 1 for OV98.sharp_upper_finite_base_4_to_25
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:57:47.029225+00:00
-- url     : https://prove2.me/submissions/b46af43d-2c40-499b-99a1-9933faf05f18

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution :
    checkSharpUpper 4 = true ∧ checkSharpUpper 5 = true ∧ checkSharpUpper 6 = true ∧
    checkSharpUpper 7 = true ∧ checkSharpUpper 8 = true ∧ checkSharpUpper 9 = true ∧
    checkSharpUpper 10 = true ∧ checkSharpUpper 11 = true ∧ checkSharpUpper 12 = true ∧
    checkSharpUpper 13 = true ∧ checkSharpUpper 14 = true ∧ checkSharpUpper 15 = true ∧
    checkSharpUpper 16 = true ∧ checkSharpUpper 17 = true ∧ checkSharpUpper 18 = true ∧
    checkSharpUpper 19 = true ∧ checkSharpUpper 20 = true ∧ checkSharpUpper 21 = true ∧
    checkSharpUpper 22 = true ∧ checkSharpUpper 23 = true ∧ checkSharpUpper 24 = true ∧
    checkSharpUpper 25 = true := by
  decide
