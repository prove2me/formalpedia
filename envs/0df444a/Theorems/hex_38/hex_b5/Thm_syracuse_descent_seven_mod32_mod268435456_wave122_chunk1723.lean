-- Prove2me | Theorems.hex_38.hex_b5.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1723
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1723
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:49.368779+00:00
-- url     : https://prove2.me/theorems/38b5e183-3efd-516f-80cd-b165e5a64023
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1723 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1723 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_4a.Def_syracuseSevenMod32New32Step18Wave122Chunk1723Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1723 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1723Classes) :
    syracuseStep^[19] n < n := by sorry
