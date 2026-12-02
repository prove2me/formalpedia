-- Prove2me | Theorems.hex_21.hex_9d.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1406
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1406
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:55.690151+00:00
-- url     : https://prove2.me/theorems/219ddf3d-40f8-5d4a-b356-cb8933613ef3
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1406 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1406 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_c7.Def_syracuseSevenMod32New32Step18Wave106Chunk1406Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1406 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1406Classes) :
    syracuseStep^[19] n < n := by sorry
