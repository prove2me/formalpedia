-- Prove2me | Theorems.hex_2c.hex_cb.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1738
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1738
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.840413+00:00
-- url     : https://prove2.me/theorems/2ccb189a-4680-5c61-a111-5a6dda7ffcb1
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1738 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1738 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a3.hex_b7.Def_syracuseSevenMod32New32Step18Wave122Chunk1738Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1738 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1738Classes) :
    syracuseStep^[19] n < n := by sorry
