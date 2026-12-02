-- Prove2me | Theorems.hex_23.hex_23.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk515
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk515
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:02.838305+00:00
-- url     : https://prove2.me/theorems/2323218b-4b7a-5969-b762-b7abf4cdfca9
-- title:
--   Syracuse 15-step descent, wave 61 chunk 515 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 515 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6c.hex_cb.Def_syracuseSevenMod32New32Step18Wave61Chunk515Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk515 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk515Classes) :
    syracuseStep^[19] n < n := by sorry
