-- Prove2me | Theorems.hex_1f.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1232
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1232
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:30.885183+00:00
-- url     : https://prove2.me/theorems/1f88fa8c-2f7e-5f2c-92ed-12a7aa53c8ad
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1232 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1232 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4e.hex_77.Def_syracuseSevenMod32New32Step18Wave97Chunk1232Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1232 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1232Classes) :
    syracuseStep^[19] n < n := by sorry
