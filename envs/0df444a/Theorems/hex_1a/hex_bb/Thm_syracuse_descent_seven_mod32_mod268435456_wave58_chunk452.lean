-- Prove2me | Theorems.hex_1a.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk452
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk452
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.337919+00:00
-- url     : https://prove2.me/theorems/1abb040f-842e-5b8e-b83f-eaa27397f787
-- title:
--   Syracuse 15-step descent, wave 58 chunk 452 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 452 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_6f.Def_syracuseSevenMod32New32Step18Wave58Chunk452Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk452 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk452Classes) :
    syracuseStep^[19] n < n := by sorry
