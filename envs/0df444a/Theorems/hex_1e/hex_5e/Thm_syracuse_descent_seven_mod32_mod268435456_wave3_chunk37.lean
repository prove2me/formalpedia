-- Prove2me | Theorems.hex_1e.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk37
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk37
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:42.067389+00:00
-- url     : https://prove2.me/theorems/1e5e59f4-7398-5399-b0dd-fd8d12e86e57
-- title:
--   Syracuse 15-step descent, wave 3 chunk 37 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 37 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e2.hex_25.Def_syracuseSevenMod32New28Step14Wave3Chunk37Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk37 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk37Classes) :
    syracuseStep^[15] n < n := by sorry
