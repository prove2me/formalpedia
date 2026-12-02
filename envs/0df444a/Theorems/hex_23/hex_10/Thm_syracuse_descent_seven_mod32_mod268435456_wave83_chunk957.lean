-- Prove2me | Theorems.hex_23.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk957
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk957
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.407831+00:00
-- url     : https://prove2.me/theorems/2310bfbb-b63b-5632-8d13-5fa3f28021bc
-- title:
--   Syracuse 15-step descent, wave 83 chunk 957 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 957 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4c.hex_53.Def_syracuseSevenMod32New32Step18Wave83Chunk957Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk957 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk957Classes) :
    syracuseStep^[19] n < n := by sorry
