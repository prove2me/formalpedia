-- Prove2me | Theorems.hex_0c.hex_81.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk76
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk76
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:46.419155+00:00
-- url     : https://prove2.me/theorems/0c81a1ef-a4e3-52ad-aef2-edea0719ebd8
-- title:
--   Syracuse 15-step descent, wave 23 chunk 76 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 76 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a3.hex_29.Def_syracuseSevenMod32New30Step14Wave23Chunk76Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk76 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk76Classes) :
    syracuseStep^[15] n < n := by sorry
