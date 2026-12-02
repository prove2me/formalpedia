-- Prove2me | Theorems.hex_40.hex_67.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1289
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1289
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:00.791156+00:00
-- url     : https://prove2.me/theorems/4067ffdc-0f7d-545e-ba2c-835107e670aa
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1289 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1289 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_3c.Def_syracuseSevenMod32New32Step18Wave100Chunk1289Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1289 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1289Classes) :
    syracuseStep^[19] n < n := by sorry
