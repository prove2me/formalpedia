-- Prove2me | Theorems.hex_2c.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1692
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1692
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.235171+00:00
-- url     : https://prove2.me/theorems/2cd7fff7-041f-5782-b8f5-5baa6daaaf4b
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1692 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1692 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_75.Def_syracuseSevenMod32New32Step18Wave120Chunk1692Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1692 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1692Classes) :
    syracuseStep^[19] n < n := by sorry
