-- Prove2me | Theorems.hex_1b.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk539
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk539
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:43.053888+00:00
-- url     : https://prove2.me/theorems/1b177e58-0192-51e0-9dc4-685af2738478
-- title:
--   Syracuse 15-step descent, wave 62 chunk 539 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 539 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2e.hex_cb.Def_syracuseSevenMod32New32Step18Wave62Chunk539Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk539 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk539Classes) :
    syracuseStep^[19] n < n := by sorry
