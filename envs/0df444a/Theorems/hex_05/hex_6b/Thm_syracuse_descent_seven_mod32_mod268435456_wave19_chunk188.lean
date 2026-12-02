-- Prove2me | Theorems.hex_05.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk188
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk188
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:49.797681+00:00
-- url     : https://prove2.me/theorems/056b23f4-b8d4-528a-88dd-6c0dcd8f72a1
-- title:
--   Syracuse 15-step descent, wave 19 chunk 188 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 188 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2b.hex_68.Def_syracuseSevenMod32New28Step16Wave19Chunk188Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk188 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk188Classes) :
    syracuseStep^[17] n < n := by sorry
