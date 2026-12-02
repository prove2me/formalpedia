-- Prove2me | Theorems.hex_0d.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave2_chunk13
-- name    : syracuse_descent_seven_mod32_mod268435456_wave2_chunk13
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:50:08.277491+00:00
-- url     : https://prove2.me/theorems/0d9afb29-fea9-5bc4-9a91-97129c09d09b
-- title:
--   Syracuse 15-step descent, wave 2 chunk 13 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 2 chunk 13 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_b5.Def_syracuseSevenMod32New28Step14Wave2Chunk13Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave2_chunk13 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave2Chunk13Classes) :
    syracuseStep^[15] n < n := by sorry
