-- Prove2me | Theorems.hex_0d.hex_49.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk94
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk94
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:17.759949+00:00
-- url     : https://prove2.me/theorems/0d498bd9-e08f-51d1-96de-e6eb23c3f522
-- title:
--   Syracuse 15-step descent, wave 6 chunk 94 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 94 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b4.hex_51.Def_syracuseSevenMod32New28Step14Wave6Chunk94Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk94 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk94Classes) :
    syracuseStep^[15] n < n := by sorry
