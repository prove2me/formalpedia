-- Prove2me | Theorems.hex_44.hex_6a.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk215
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk215
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:21:59.984591+00:00
-- url     : https://prove2.me/theorems/446aa882-2f82-561c-a9ec-1fb7f62074d0
-- title:
--   Syracuse 15-step descent, wave 46 chunk 215 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 215 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6c.hex_da.Def_syracuseSevenMod32New32Step18Wave46Chunk215Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk215 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk215Classes) :
    syracuseStep^[19] n < n := by sorry
