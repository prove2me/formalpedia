-- Prove2me | Theorems.hex_3c.hex_09.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk90
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk90
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.069688+00:00
-- url     : https://prove2.me/theorems/3c093230-2fe5-5bb0-afff-6d01229c3502
-- title:
--   Syracuse 15-step descent, wave 40 chunk 90 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 90 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_71.hex_fc.Def_syracuseSevenMod32New32Step18Wave40Chunk90Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk90 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk90Classes) :
    syracuseStep^[19] n < n := by sorry
