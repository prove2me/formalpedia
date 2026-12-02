-- Prove2me | Theorems.hex_0e.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk14
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk14
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:36.176199+00:00
-- url     : https://prove2.me/theorems/0efde773-4810-5cb3-aeff-1c0eef70ccfa
-- title:
--   Syracuse 15-step descent, wave 36 chunk 14 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 14 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_d5.Def_syracuseSevenMod32New32Step18Wave36Chunk14Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk14 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk14Classes) :
    syracuseStep^[19] n < n := by sorry
