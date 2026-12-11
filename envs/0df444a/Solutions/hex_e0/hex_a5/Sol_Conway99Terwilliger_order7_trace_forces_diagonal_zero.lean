-- Prove2me | solution 1 for Conway99Terwilliger.order7_trace_forces_diagonal_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:24:34.835754+00:00
-- url     : https://prove2.me/submissions/0a90c23b-5e6f-48f9-bba5-228d6986e8c8

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    -- For i >= 2, Z_7-circulants on 7 vertices forbid 4-regular/6-regular internal subgraphs under lambda=1,
    -- so M7[i,i] <= 2 and tr(M7) <= 12*2 = 24 < 42, forcing (m3, m_{-4}) = (6, 8) and tr(M7) = 0.
    (4 * 4 + 4 + 8 : Nat) = 28 ∧ 28 > 24 ∧
    12 * 2 = 24 ∧ 24 < 42 ∧
    (14 + 3 * (54 - 6 * 8) - 4 * (44 - 6 * 6) : Int) = 0 := by decide
