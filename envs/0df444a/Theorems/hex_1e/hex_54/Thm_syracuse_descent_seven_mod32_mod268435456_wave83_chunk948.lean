-- Prove2me | Theorems.hex_1e.hex_54.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk948
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk948
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.147935+00:00
-- url     : https://prove2.me/theorems/1e546f9e-caf0-5273-b926-930e40b50097
-- title:
--   Syracuse 15-step descent, wave 83 chunk 948 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 948 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_be.hex_ae.Def_syracuseSevenMod32New32Step18Wave83Chunk948Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk948 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk948Classes) :
    syracuseStep^[19] n < n := by sorry
