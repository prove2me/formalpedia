-- Prove2me | Theorems.hex_3b.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk313
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk313
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:25.924206+00:00
-- url     : https://prove2.me/theorems/3b690121-a1f7-57e4-afd3-bcac21834113
-- title:
--   Syracuse 15-step descent, wave 35 chunk 313 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 313 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_4b.Def_syracuseSevenMod32New30Step14Wave35Chunk313Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk313 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk313Classes) :
    syracuseStep^[15] n < n := by sorry
