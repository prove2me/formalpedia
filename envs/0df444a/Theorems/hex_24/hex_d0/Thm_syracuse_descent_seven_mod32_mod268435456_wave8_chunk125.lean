-- Prove2me | Theorems.hex_24.hex_d0.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk125
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk125
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.65787+00:00
-- url     : https://prove2.me/theorems/24d0ccc2-9db7-5e4d-98a0-a25f76a1be64
-- title:
--   Syracuse 15-step descent, wave 8 chunk 125 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 125 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_5b.Def_syracuseSevenMod32New28Step14Wave8Chunk125Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk125 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk125Classes) :
    syracuseStep^[15] n < n := by sorry
