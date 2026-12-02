-- Prove2me | Theorems.hex_0a.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk43
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk43
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:54.322082+00:00
-- url     : https://prove2.me/theorems/0a8bd575-2721-518a-99b5-edf625b69640
-- title:
--   Syracuse 15-step descent, wave 22 chunk 43 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 43 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_0c.Def_syracuseSevenMod32New30Step14Wave22Chunk43Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk43 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk43Classes) :
    syracuseStep^[15] n < n := by sorry
