-- Prove2me | Theorems.hex_14.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk721
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk721
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:04.991444+00:00
-- url     : https://prove2.me/theorems/14a07fad-5de8-528b-8abd-62ba0e7f3285
-- title:
--   Syracuse 15-step descent, wave 72 chunk 721 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 721 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e5.hex_e4.Def_syracuseSevenMod32New32Step18Wave72Chunk721Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk721 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk721Classes) :
    syracuseStep^[19] n < n := by sorry
