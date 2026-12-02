-- Prove2me | Theorems.hex_21.hex_ca.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk109
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk109
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:38.058137+00:00
-- url     : https://prove2.me/theorems/21ca9fab-e7c9-5919-b695-ba53a10f400d
-- title:
--   Syracuse 15-step descent, wave 7 chunk 109 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 109 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_04.hex_f9.Def_syracuseSevenMod32New28Step14Wave7Chunk109Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk109 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk109Classes) :
    syracuseStep^[15] n < n := by sorry
