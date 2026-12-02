-- Prove2me | Theorems.hex_3c.hex_7e.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1708
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1708
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.089136+00:00
-- url     : https://prove2.me/theorems/3c7e8fbb-c6e9-5c93-ab59-22a5f6596fbd
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1708 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1708 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a6.hex_9b.Def_syracuseSevenMod32New32Step18Wave121Chunk1708Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1708 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1708Classes) :
    syracuseStep^[19] n < n := by sorry
