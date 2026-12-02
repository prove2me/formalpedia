-- Prove2me | Theorems.hex_27.hex_f9.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk86
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk86
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:17.13378+00:00
-- url     : https://prove2.me/theorems/27f9f8a5-f060-5dbf-a900-d4264011b871
-- title:
--   Syracuse 15-step descent, wave 6 chunk 86 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 86 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_09.hex_61.Def_syracuseSevenMod32New28Step14Wave6Chunk86Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk86 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk86Classes) :
    syracuseStep^[15] n < n := by sorry
