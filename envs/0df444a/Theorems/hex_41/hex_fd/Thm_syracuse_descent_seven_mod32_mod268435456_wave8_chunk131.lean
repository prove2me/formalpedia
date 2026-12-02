-- Prove2me | Theorems.hex_41.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk131
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk131
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.988934+00:00
-- url     : https://prove2.me/theorems/41fd1864-2bb8-50d3-967d-db18de957493
-- title:
--   Syracuse 15-step descent, wave 8 chunk 131 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 131 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4b.hex_58.Def_syracuseSevenMod32New28Step14Wave8Chunk131Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk131 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk131Classes) :
    syracuseStep^[15] n < n := by sorry
