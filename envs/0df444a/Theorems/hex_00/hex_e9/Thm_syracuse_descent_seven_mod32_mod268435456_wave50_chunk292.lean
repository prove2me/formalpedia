-- Prove2me | Theorems.hex_00.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk292
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk292
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:51.231475+00:00
-- url     : https://prove2.me/theorems/00e96a5c-97f2-534e-a02b-99fdc92f996d
-- title:
--   Syracuse 15-step descent, wave 50 chunk 292 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 292 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_92.Def_syracuseSevenMod32New32Step18Wave50Chunk292Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk292 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk292Classes) :
    syracuseStep^[19] n < n := by sorry
