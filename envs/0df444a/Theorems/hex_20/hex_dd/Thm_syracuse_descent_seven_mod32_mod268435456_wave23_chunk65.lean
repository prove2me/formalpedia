-- Prove2me | Theorems.hex_20.hex_dd.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk65
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk65
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:45.651384+00:00
-- url     : https://prove2.me/theorems/20ddf28f-e605-52b3-a0c8-27fc09680800
-- title:
--   Syracuse 15-step descent, wave 23 chunk 65 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 65 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e9.hex_51.Def_syracuseSevenMod32New30Step14Wave23Chunk65Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk65 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk65Classes) :
    syracuseStep^[15] n < n := by sorry
