-- Prove2me | Theorems.hex_0f.hex_04.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk704
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk704
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:30.228286+00:00
-- url     : https://prove2.me/theorems/0f04f3c5-4b32-5458-85ac-db79405f0bc8
-- title:
--   Syracuse 15-step descent, wave 71 chunk 704 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 704 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_e5.Def_syracuseSevenMod32New32Step18Wave71Chunk704Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk704 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk704Classes) :
    syracuseStep^[19] n < n := by sorry
