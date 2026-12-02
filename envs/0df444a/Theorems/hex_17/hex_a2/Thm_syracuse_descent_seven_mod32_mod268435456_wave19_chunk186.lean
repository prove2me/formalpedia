-- Prove2me | Theorems.hex_17.hex_a2.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk186
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk186
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.015309+00:00
-- url     : https://prove2.me/theorems/17a2dd3d-1344-512f-9d4a-4a90d4de802f
-- title:
--   Syracuse 15-step descent, wave 19 chunk 186 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 186 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_3f.Def_syracuseSevenMod32New28Step16Wave19Chunk186Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk186 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk186Classes) :
    syracuseStep^[17] n < n := by sorry
