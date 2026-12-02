-- Prove2me | Theorems.hex_46.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk55
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk55
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.550164+00:00
-- url     : https://prove2.me/theorems/4655d2aa-647d-5c5f-a989-32616cdeee46
-- title:
--   Syracuse 15-step descent, wave 12 chunk 55 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 55 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_1f.Def_syracuseSevenMod32New28Step16Wave12Chunk55Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk55 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk55Classes) :
    syracuseStep^[17] n < n := by sorry
