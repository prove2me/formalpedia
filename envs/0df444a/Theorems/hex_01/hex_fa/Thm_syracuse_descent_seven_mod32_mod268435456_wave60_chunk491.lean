-- Prove2me | Theorems.hex_01.hex_fa.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk491
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk491
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:23.080453+00:00
-- url     : https://prove2.me/theorems/01fad822-d2ea-5bff-b8b0-0d8ea5e35a8f
-- title:
--   Syracuse 15-step descent, wave 60 chunk 491 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 491 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_22.Def_syracuseSevenMod32New32Step18Wave60Chunk491Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk491 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk491Classes) :
    syracuseStep^[19] n < n := by sorry
