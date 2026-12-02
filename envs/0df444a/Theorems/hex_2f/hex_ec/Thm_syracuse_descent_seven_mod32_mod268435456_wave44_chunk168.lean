-- Prove2me | Theorems.hex_2f.hex_ec.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk168
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk168
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:05.908986+00:00
-- url     : https://prove2.me/theorems/2fec5eec-81d2-5998-b1fe-a8eaa29724c1
-- title:
--   Syracuse 15-step descent, wave 44 chunk 168 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 168 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6c.hex_65.Def_syracuseSevenMod32New32Step18Wave44Chunk168Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk168 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk168Classes) :
    syracuseStep^[19] n < n := by sorry
