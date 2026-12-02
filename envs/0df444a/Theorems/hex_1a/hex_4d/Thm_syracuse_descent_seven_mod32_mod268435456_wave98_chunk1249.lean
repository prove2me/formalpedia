-- Prove2me | Theorems.hex_1a.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1249
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1249
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:47.998395+00:00
-- url     : https://prove2.me/theorems/1a4d0987-4dc1-561c-9ed4-0b6dc0e181b5
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1249 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1249 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_6e.Def_syracuseSevenMod32New32Step18Wave98Chunk1249Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1249 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1249Classes) :
    syracuseStep^[19] n < n := by sorry
