-- Prove2me | Theorems.hex_29.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk107
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk107
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:21.478726+00:00
-- url     : https://prove2.me/theorems/29a051c2-5fe5-542e-b616-bce2b7e331a8
-- title:
--   Syracuse 15-step descent, wave 25 chunk 107 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 107 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_24.hex_1e.Def_syracuseSevenMod32New30Step14Wave25Chunk107Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk107 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk107Classes) :
    syracuseStep^[15] n < n := by sorry
