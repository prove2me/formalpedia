-- Prove2me | Theorems.hex_3f.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk100
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk100
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:18.564299+00:00
-- url     : https://prove2.me/theorems/3f73ac47-a985-5f46-89ee-5b0307f62160
-- title:
--   Syracuse 15-step descent, wave 6 chunk 100 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 100 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_2f.Def_syracuseSevenMod32New28Step14Wave6Chunk100Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk100 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk100Classes) :
    syracuseStep^[15] n < n := by sorry
