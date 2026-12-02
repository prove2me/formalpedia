-- Prove2me | Theorems.hex_40.hex_52.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk40
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk40
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:42.561718+00:00
-- url     : https://prove2.me/theorems/40521445-c75b-5c0a-9bff-81f2bb1f6975
-- title:
--   Syracuse 15-step descent, wave 3 chunk 40 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 40 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_e3.Def_syracuseSevenMod32New28Step14Wave3Chunk40Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk40 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk40Classes) :
    syracuseStep^[15] n < n := by sorry
