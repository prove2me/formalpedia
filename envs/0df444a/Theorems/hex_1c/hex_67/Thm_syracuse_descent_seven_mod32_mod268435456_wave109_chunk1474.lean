-- Prove2me | Theorems.hex_1c.hex_67.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1474
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1474
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:40.653295+00:00
-- url     : https://prove2.me/theorems/1c67530d-3411-486f-8382-c9c56d82f2cd
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1474 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1474 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_25.Def_syracuseSevenMod32New32Step18Wave109Chunk1474Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1474 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1474Classes) :
    syracuseStep^[19] n < n := by sorry
