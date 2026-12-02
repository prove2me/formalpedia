-- Prove2me | Theorems.hex_3a.hex_72.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk95
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk95
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:34.826152+00:00
-- url     : https://prove2.me/theorems/3a72ac84-87a1-5b89-b0f8-5eba2da3493f
-- title:
--   Syracuse 15-step descent, wave 24 chunk 95 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 95 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_db.Def_syracuseSevenMod32New30Step14Wave24Chunk95Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk95 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk95Classes) :
    syracuseStep^[15] n < n := by sorry
