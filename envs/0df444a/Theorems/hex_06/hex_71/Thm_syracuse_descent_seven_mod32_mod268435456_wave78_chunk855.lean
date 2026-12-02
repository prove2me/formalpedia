-- Prove2me | Theorems.hex_06.hex_71.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk855
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk855
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:14.354619+00:00
-- url     : https://prove2.me/theorems/06717e55-33cc-59cf-a0b8-8700a9a3c6c2
-- title:
--   Syracuse 15-step descent, wave 78 chunk 855 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 855 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ef.hex_6d.Def_syracuseSevenMod32New32Step18Wave78Chunk855Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk855 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk855Classes) :
    syracuseStep^[19] n < n := by sorry
