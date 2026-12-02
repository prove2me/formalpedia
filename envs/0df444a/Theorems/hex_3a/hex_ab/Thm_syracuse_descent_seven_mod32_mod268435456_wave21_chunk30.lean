-- Prove2me | Theorems.hex_3a.hex_ab.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk30
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk30
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:58.452929+00:00
-- url     : https://prove2.me/theorems/3aab910a-418c-5ad3-9f34-a0493146764f
-- title:
--   Syracuse 15-step descent, wave 21 chunk 30 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 30 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e4.hex_16.Def_syracuseSevenMod32New30Step14Wave21Chunk30Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk30 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk30Classes) :
    syracuseStep^[15] n < n := by sorry
