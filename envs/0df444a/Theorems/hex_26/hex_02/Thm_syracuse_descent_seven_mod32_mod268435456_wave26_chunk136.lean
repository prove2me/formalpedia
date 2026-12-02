-- Prove2me | Theorems.hex_26.hex_02.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk136
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk136
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:37.234797+00:00
-- url     : https://prove2.me/theorems/26027ee8-2c11-51bc-a321-e38fb5e048a1
-- title:
--   Syracuse 15-step descent, wave 26 chunk 136 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 136 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0f.hex_03.Def_syracuseSevenMod32New30Step14Wave26Chunk136Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk136 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk136Classes) :
    syracuseStep^[15] n < n := by sorry
