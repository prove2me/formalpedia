-- Prove2me | Theorems.hex_42.hex_1f.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk744
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk744
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:38.291066+00:00
-- url     : https://prove2.me/theorems/421fed25-dc2f-5a7a-a523-a0849385f6db
-- title:
--   Syracuse 15-step descent, wave 73 chunk 744 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 744 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_d3.Def_syracuseSevenMod32New32Step18Wave73Chunk744Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk744 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk744Classes) :
    syracuseStep^[19] n < n := by sorry
