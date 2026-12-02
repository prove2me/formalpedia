-- Prove2me | Theorems.hex_24.hex_a1.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk177
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk177
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:40.777962+00:00
-- url     : https://prove2.me/theorems/24a12d92-2e30-5fd5-84c3-39a1affe8835
-- title:
--   Syracuse 15-step descent, wave 28 chunk 177 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 177 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_41.Def_syracuseSevenMod32New30Step14Wave28Chunk177Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk177 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk177Classes) :
    syracuseStep^[15] n < n := by sorry
