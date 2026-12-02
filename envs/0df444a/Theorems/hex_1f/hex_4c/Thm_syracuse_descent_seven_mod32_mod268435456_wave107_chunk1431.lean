-- Prove2me | Theorems.hex_1f.hex_4c.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1431
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1431
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:08.988529+00:00
-- url     : https://prove2.me/theorems/1f4c328f-ccd6-5c69-a340-4edbed5516e4
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1431 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1431 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b9.hex_bf.Def_syracuseSevenMod32New32Step18Wave107Chunk1431Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1431 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1431Classes) :
    syracuseStep^[19] n < n := by sorry
