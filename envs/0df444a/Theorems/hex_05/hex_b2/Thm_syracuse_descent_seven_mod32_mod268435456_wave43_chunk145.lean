-- Prove2me | Theorems.hex_05.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk145
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk145
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:37.967985+00:00
-- url     : https://prove2.me/theorems/05b218da-cdd1-42dc-9b22-c690c6c78177
-- title:
--   Syracuse 15-step descent, wave 43 chunk 145 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 145 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7a.hex_d5.Def_syracuseSevenMod32New32Step18Wave43Chunk145Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk145 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk145Classes) :
    syracuseStep^[19] n < n := by sorry
