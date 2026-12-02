-- Prove2me | Theorems.hex_07.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1155
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1155
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:06.045168+00:00
-- url     : https://prove2.me/theorems/07fe54b9-9ed8-579c-8ef2-e8513dafabb5
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1155 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1155 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dd.hex_9d.Def_syracuseSevenMod32New32Step18Wave93Chunk1155Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1155 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1155Classes) :
    syracuseStep^[19] n < n := by sorry
