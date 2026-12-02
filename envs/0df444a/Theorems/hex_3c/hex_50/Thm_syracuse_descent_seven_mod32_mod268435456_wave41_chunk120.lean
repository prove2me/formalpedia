-- Prove2me | Theorems.hex_3c.hex_50.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk120
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk120
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:04.096579+00:00
-- url     : https://prove2.me/theorems/3c508bd1-ea33-5ba5-b102-ad3d03ff3099
-- title:
--   Syracuse 15-step descent, wave 41 chunk 120 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 120 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_68.hex_9a.Def_syracuseSevenMod32New32Step18Wave41Chunk120Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk120 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk120Classes) :
    syracuseStep^[19] n < n := by sorry
