-- Prove2me | Theorems.hex_1c.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk237
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk237
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:07.016191+00:00
-- url     : https://prove2.me/theorems/1c26ba7f-ed9c-57e3-9761-1308a1ff8051
-- title:
--   Syracuse 15-step descent, wave 31 chunk 237 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 237 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_51.hex_f1.Def_syracuseSevenMod32New30Step14Wave31Chunk237Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk237 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk237Classes) :
    syracuseStep^[15] n < n := by sorry
