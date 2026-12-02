-- Prove2me | Theorems.hex_09.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave49_chunk269
-- name    : syracuse_descent_seven_mod32_mod268435456_wave49_chunk269
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:53:28.255427+00:00
-- url     : https://prove2.me/theorems/09787327-6ee5-5364-afbc-f5f8a884c0f2
-- title:
--   Syracuse 15-step descent, wave 49 chunk 269 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 49 chunk 269 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_2a.Def_syracuseSevenMod32New32Step18Wave49Chunk269Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave49_chunk269 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave49Chunk269Classes) :
    syracuseStep^[19] n < n := by sorry
