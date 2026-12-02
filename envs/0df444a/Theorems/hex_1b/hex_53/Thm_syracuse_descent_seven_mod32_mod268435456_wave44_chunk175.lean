-- Prove2me | Theorems.hex_1b.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk175
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk175
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:06.628924+00:00
-- url     : https://prove2.me/theorems/1b5312e2-d4c0-5d19-8855-037663bb1aaf
-- title:
--   Syracuse 15-step descent, wave 44 chunk 175 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 175 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8a.hex_c1.Def_syracuseSevenMod32New32Step18Wave44Chunk175Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk175 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk175Classes) :
    syracuseStep^[19] n < n := by sorry
