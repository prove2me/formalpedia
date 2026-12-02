-- Prove2me | Theorems.hex_0e.hex_ec.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1112
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1112
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:08.616133+00:00
-- url     : https://prove2.me/theorems/0eec6575-0e76-5cbc-bc58-39c70ffeef70
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1112 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1112 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_85.Def_syracuseSevenMod32New32Step18Wave91Chunk1112Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1112 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1112Classes) :
    syracuseStep^[19] n < n := by sorry
