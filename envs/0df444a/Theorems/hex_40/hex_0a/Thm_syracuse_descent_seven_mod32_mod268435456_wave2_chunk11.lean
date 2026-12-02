-- Prove2me | Theorems.hex_40.hex_0a.Thm_syracuse_descent_seven_mod32_mod268435456_wave2_chunk11
-- name    : syracuse_descent_seven_mod32_mod268435456_wave2_chunk11
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:50:07.899546+00:00
-- url     : https://prove2.me/theorems/400a42c6-0ab9-5275-b057-1eba3e01f1aa
-- title:
--   Syracuse 15-step descent, wave 2 chunk 11 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 2 chunk 11 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_24.hex_f7.Def_syracuseSevenMod32New28Step14Wave2Chunk11Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave2_chunk11 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave2Chunk11Classes) :
    syracuseStep^[15] n < n := by sorry
