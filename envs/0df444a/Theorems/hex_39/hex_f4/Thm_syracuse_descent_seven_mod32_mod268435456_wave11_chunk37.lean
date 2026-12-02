-- Prove2me | Theorems.hex_39.hex_f4.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk37
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk37
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:17.219167+00:00
-- url     : https://prove2.me/theorems/39f46618-af3b-576c-9f70-b193284f8413
-- title:
--   Syracuse 15-step descent, wave 11 chunk 37 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 37 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_c1.Def_syracuseSevenMod32New28Step16Wave11Chunk37Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk37 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk37Classes) :
    syracuseStep^[17] n < n := by sorry
