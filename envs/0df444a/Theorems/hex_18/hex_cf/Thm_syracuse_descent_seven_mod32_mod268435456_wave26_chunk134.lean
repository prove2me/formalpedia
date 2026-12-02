-- Prove2me | Theorems.hex_18.hex_cf.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk134
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk134
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:36.521885+00:00
-- url     : https://prove2.me/theorems/18cfa4db-4966-5c3b-933c-040c353e0b74
-- title:
--   Syracuse 15-step descent, wave 26 chunk 134 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 134 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8a.hex_fa.Def_syracuseSevenMod32New30Step14Wave26Chunk134Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk134 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk134Classes) :
    syracuseStep^[15] n < n := by sorry
