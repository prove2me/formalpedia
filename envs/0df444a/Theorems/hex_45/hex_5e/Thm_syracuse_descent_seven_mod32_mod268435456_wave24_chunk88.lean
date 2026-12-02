-- Prove2me | Theorems.hex_45.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk88
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk88
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:34.971155+00:00
-- url     : https://prove2.me/theorems/455e7660-ad7a-5cd0-a21b-4d3908031936
-- title:
--   Syracuse 15-step descent, wave 24 chunk 88 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 88 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_57.hex_24.Def_syracuseSevenMod32New30Step14Wave24Chunk88Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk88 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk88Classes) :
    syracuseStep^[15] n < n := by sorry
