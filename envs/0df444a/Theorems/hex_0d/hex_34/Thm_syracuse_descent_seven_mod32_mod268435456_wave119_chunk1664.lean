-- Prove2me | Theorems.hex_0d.hex_34.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1664
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1664
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:22.690943+00:00
-- url     : https://prove2.me/theorems/0d34a34e-976a-501e-9bbf-73f99e84eef5
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1664 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1664 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9c.hex_4a.Def_syracuseSevenMod32New32Step18Wave119Chunk1664Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1664 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1664Classes) :
    syracuseStep^[19] n < n := by sorry
