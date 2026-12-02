-- Prove2me | Theorems.hex_15.hex_21.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk24
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk24
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:41.905643+00:00
-- url     : https://prove2.me/theorems/15211bec-672c-583b-9f44-16797fc6ec5f
-- title:
--   Syracuse 15-step descent, wave 3 chunk 24 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 24 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4c.hex_06.Def_syracuseSevenMod32New28Step14Wave3Chunk24Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk24 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk24Classes) :
    syracuseStep^[15] n < n := by sorry
