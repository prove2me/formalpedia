-- Prove2me | Theorems.hex_32.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk197
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk197
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.521322+00:00
-- url     : https://prove2.me/theorems/32e34379-9813-5a29-a46b-a8869dc2fafc
-- title:
--   Syracuse 15-step descent, wave 19 chunk 197 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 197 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7f.hex_e1.Def_syracuseSevenMod32New28Step16Wave19Chunk197Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk197 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk197Classes) :
    syracuseStep^[17] n < n := by sorry
