-- Prove2me | Theorems.hex_39.hex_42.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1700
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1700
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.822966+00:00
-- url     : https://prove2.me/theorems/39421e6d-9109-5af4-84b5-39f083946be9
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1700 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1700 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_57.hex_36.Def_syracuseSevenMod32New32Step18Wave120Chunk1700Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1700 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1700Classes) :
    syracuseStep^[19] n < n := by sorry
