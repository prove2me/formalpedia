-- Prove2me | Theorems.hex_3f.hex_c5.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk783
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk783
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:37.223816+00:00
-- url     : https://prove2.me/theorems/3fc5783c-9e43-5875-ae7c-13326f213306
-- title:
--   Syracuse 15-step descent, wave 75 chunk 783 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 783 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8a.hex_7d.Def_syracuseSevenMod32New32Step18Wave75Chunk783Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk783 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk783Classes) :
    syracuseStep^[19] n < n := by sorry
