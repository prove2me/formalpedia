-- Prove2me | Theorems.hex_20.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk75
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk75
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:35.477131+00:00
-- url     : https://prove2.me/theorems/20fedbdf-b98a-51a1-8ac7-0d8a997f4afe
-- title:
--   Syracuse 15-step descent, wave 13 chunk 75 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 75 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_c5.Def_syracuseSevenMod32New28Step16Wave13Chunk75Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk75 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk75Classes) :
    syracuseStep^[17] n < n := by sorry
