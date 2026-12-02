-- Prove2me | Theorems.hex_29.hex_aa.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk80
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk80
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:46.333713+00:00
-- url     : https://prove2.me/theorems/29aa55c8-6a74-50bb-a449-78844384b7c5
-- title:
--   Syracuse 15-step descent, wave 23 chunk 80 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 80 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_32.Def_syracuseSevenMod32New30Step14Wave23Chunk80Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk80 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk80Classes) :
    syracuseStep^[15] n < n := by sorry
