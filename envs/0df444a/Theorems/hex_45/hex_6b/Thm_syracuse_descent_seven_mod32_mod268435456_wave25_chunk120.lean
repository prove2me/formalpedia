-- Prove2me | Theorems.hex_45.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk120
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk120
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:22.74059+00:00
-- url     : https://prove2.me/theorems/456b8b29-eb72-5bc6-bf71-2bd76c3f30a5
-- title:
--   Syracuse 15-step descent, wave 25 chunk 120 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 120 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ce.hex_18.Def_syracuseSevenMod32New30Step14Wave25Chunk120Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk120 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk120Classes) :
    syracuseStep^[15] n < n := by sorry
