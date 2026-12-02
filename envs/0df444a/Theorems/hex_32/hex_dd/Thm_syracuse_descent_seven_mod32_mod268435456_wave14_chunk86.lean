-- Prove2me | Theorems.hex_32.hex_dd.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk86
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk86
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:39.828844+00:00
-- url     : https://prove2.me/theorems/32dd0b6d-e9e6-52c8-9ae2-bc394539447c
-- title:
--   Syracuse 15-step descent, wave 14 chunk 86 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 86 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_af.hex_7c.Def_syracuseSevenMod32New28Step16Wave14Chunk86Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk86 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk86Classes) :
    syracuseStep^[17] n < n := by sorry
