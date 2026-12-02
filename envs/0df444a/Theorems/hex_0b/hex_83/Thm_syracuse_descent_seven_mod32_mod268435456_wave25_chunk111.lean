-- Prove2me | Theorems.hex_0b.hex_83.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk111
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk111
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:21.621832+00:00
-- url     : https://prove2.me/theorems/0b8344ba-6419-5557-aeed-a39f31efc7f6
-- title:
--   Syracuse 15-step descent, wave 25 chunk 111 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 111 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_f4.Def_syracuseSevenMod32New30Step14Wave25Chunk111Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk111 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk111Classes) :
    syracuseStep^[15] n < n := by sorry
