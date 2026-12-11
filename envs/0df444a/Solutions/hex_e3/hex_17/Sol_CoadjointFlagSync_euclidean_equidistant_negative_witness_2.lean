-- Prove2me | solution 2 for CoadjointFlagSync.euclidean_equidistant_negative_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:30:43.182849+00:00
-- url     : https://prove2.me/submissions/3bc06dbf-9ab0-4fc3-85b6-8b4a13f3122e

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution :
    2 * 4 * (4 * 4 - 32 : Int) = -128 ∧ (-128 : Int) < 0 :=
  ⟨by omega, by omega⟩
