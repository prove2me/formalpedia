-- Prove2me | Theorems.hex_2c.hex_97.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk147
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk147
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.343017+00:00
-- url     : https://prove2.me/theorems/2c97bf4d-bfdc-510c-894b-7aef27055799
-- title:
--   Syracuse 15-step descent, wave 17 chunk 147 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 147 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7c.hex_fb.Def_syracuseSevenMod32New28Step16Wave17Chunk147Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk147 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk147Classes) :
    syracuseStep^[17] n < n := by sorry
