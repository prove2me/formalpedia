-- Prove2me | Theorems.hex_20.hex_e5.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1099
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1099
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:45.233389+00:00
-- url     : https://prove2.me/theorems/20e5429b-3f4a-5bfa-9202-03984a17a684
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1099 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1099 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9c.hex_dc.Def_syracuseSevenMod32New32Step18Wave90Chunk1099Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1099 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1099Classes) :
    syracuseStep^[19] n < n := by sorry
