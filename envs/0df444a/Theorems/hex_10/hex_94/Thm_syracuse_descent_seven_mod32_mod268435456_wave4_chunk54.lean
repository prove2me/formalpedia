-- Prove2me | Theorems.hex_10.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk54
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk54
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:15.951457+00:00
-- url     : https://prove2.me/theorems/10947823-2be8-5a54-ba2f-669d2754ef49
-- title:
--   Syracuse 15-step descent, wave 4 chunk 54 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 54 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_f9.Def_syracuseSevenMod32New28Step14Wave4Chunk54Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk54 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk54Classes) :
    syracuseStep^[15] n < n := by sorry
