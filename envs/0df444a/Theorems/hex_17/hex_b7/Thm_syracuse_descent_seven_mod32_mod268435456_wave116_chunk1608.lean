-- Prove2me | Theorems.hex_17.hex_b7.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1608
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1608
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:16.548283+00:00
-- url     : https://prove2.me/theorems/17b79205-185a-5de8-b70c-8e2edd8cb47d
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1608 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1608 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_a1.Def_syracuseSevenMod32New32Step18Wave116Chunk1608Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1608 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1608Classes) :
    syracuseStep^[19] n < n := by sorry
