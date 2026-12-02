-- Prove2me | Theorems.hex_12.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk945
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk945
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:58:59.831649+00:00
-- url     : https://prove2.me/theorems/127a25a8-682f-5d93-bf60-8de4a19c3462
-- title:
--   Syracuse 15-step descent, wave 83 chunk 945 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 945 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_28.Def_syracuseSevenMod32New32Step18Wave83Chunk945Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk945 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk945Classes) :
    syracuseStep^[19] n < n := by sorry
