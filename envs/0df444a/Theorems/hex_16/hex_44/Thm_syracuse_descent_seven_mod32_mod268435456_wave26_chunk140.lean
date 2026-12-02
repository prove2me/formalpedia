-- Prove2me | Theorems.hex_16.hex_44.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk140
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk140
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:37.510161+00:00
-- url     : https://prove2.me/theorems/1644f117-17e5-55ff-b52d-c672755a6d6b
-- title:
--   Syracuse 15-step descent, wave 26 chunk 140 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 140 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_18.Def_syracuseSevenMod32New30Step14Wave26Chunk140Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk140 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk140Classes) :
    syracuseStep^[15] n < n := by sorry
