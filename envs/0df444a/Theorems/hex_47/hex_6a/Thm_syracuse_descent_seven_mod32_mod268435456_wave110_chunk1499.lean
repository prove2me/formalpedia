-- Prove2me | Theorems.hex_47.hex_6a.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1499
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1499
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:28.930457+00:00
-- url     : https://prove2.me/theorems/476afe0d-b938-55c7-a4ff-cc8c6d26fed6
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1499 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1499 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a3.hex_94.Def_syracuseSevenMod32New32Step18Wave110Chunk1499Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1499 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1499Classes) :
    syracuseStep^[19] n < n := by sorry
