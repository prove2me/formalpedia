-- Prove2me | Theorems.hex_27.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk66
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk66
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:45.372829+00:00
-- url     : https://prove2.me/theorems/27b40037-f057-5bac-a580-5587640e85f2
-- title:
--   Syracuse 15-step descent, wave 23 chunk 66 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 66 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_6b.Def_syracuseSevenMod32New30Step14Wave23Chunk66Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk66 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk66Classes) :
    syracuseStep^[15] n < n := by sorry
