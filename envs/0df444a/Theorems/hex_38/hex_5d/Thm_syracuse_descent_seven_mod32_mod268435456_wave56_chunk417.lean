-- Prove2me | Theorems.hex_38.hex_5d.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk417
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk417
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:41.060173+00:00
-- url     : https://prove2.me/theorems/385d5567-2b58-507c-b3ad-40a70688c393
-- title:
--   Syracuse 15-step descent, wave 56 chunk 417 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 417 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b9.hex_ac.Def_syracuseSevenMod32New32Step18Wave56Chunk417Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk417 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk417Classes) :
    syracuseStep^[19] n < n := by sorry
