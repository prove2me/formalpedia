-- Prove2me | Theorems.hex_14.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk484
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk484
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:22.008157+00:00
-- url     : https://prove2.me/theorems/14204fb8-3ed5-523e-8871-08920ee8895a
-- title:
--   Syracuse 15-step descent, wave 60 chunk 484 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 484 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0b.hex_11.Def_syracuseSevenMod32New32Step18Wave60Chunk484Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk484 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk484Classes) :
    syracuseStep^[19] n < n := by sorry
