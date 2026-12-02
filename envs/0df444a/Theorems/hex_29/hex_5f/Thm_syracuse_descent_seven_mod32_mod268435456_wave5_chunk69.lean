-- Prove2me | Theorems.hex_29.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk69
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk69
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:08.46345+00:00
-- url     : https://prove2.me/theorems/295f6a98-c4ea-560a-a09c-61863422d702
-- title:
--   Syracuse 15-step descent, wave 5 chunk 69 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 69 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_a5.Def_syracuseSevenMod32New28Step14Wave5Chunk69Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk69 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk69Classes) :
    syracuseStep^[15] n < n := by sorry
