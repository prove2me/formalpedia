-- Prove2me | Theorems.hex_3b.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk157
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk157
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.885962+00:00
-- url     : https://prove2.me/theorems/3b6b858f-2382-5ecf-a344-4622d947a728
-- title:
--   Syracuse 15-step descent, wave 9 chunk 157 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 157 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_45.hex_df.Def_syracuseSevenMod32New28Step14Wave9Chunk157Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk157 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk157Classes) :
    syracuseStep^[15] n < n := by sorry
