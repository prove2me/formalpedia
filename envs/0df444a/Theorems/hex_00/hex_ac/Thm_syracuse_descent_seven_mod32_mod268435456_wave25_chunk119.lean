-- Prove2me | Theorems.hex_00.hex_ac.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk119
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk119
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:21.808664+00:00
-- url     : https://prove2.me/theorems/00ac8e26-a506-521c-9e95-4973508d5f18
-- title:
--   Syracuse 15-step descent, wave 25 chunk 119 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 119 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_29.hex_60.Def_syracuseSevenMod32New30Step14Wave25Chunk119Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk119 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk119Classes) :
    syracuseStep^[15] n < n := by sorry
