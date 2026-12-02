-- Prove2me | Theorems.hex_41.hex_36.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk61
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk61
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:44.994639+00:00
-- url     : https://prove2.me/theorems/413646e3-c17b-5fad-82fc-d05a9feb89e7
-- title:
--   Syracuse 15-step descent, wave 23 chunk 61 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 61 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_01.hex_81.Def_syracuseSevenMod32New30Step14Wave23Chunk61Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk61 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk61Classes) :
    syracuseStep^[15] n < n := by sorry
