-- Prove2me | Theorems.hex_31.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk163
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk163
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:39.23523+00:00
-- url     : https://prove2.me/theorems/31a97a49-e694-5f48-b657-b99929250a53
-- title:
--   Syracuse 15-step descent, wave 28 chunk 163 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 163 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ef.hex_36.Def_syracuseSevenMod32New30Step14Wave28Chunk163Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk163 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk163Classes) :
    syracuseStep^[15] n < n := by sorry
