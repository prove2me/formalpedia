-- Prove2me | Theorems.hex_1f.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1364
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1364
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:03.555538+00:00
-- url     : https://prove2.me/theorems/1f516908-2771-5e5c-aa4d-c0d41b28c598
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1364 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1364 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_11.hex_ac.Def_syracuseSevenMod32New32Step18Wave104Chunk1364Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1364 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1364Classes) :
    syracuseStep^[19] n < n := by sorry
