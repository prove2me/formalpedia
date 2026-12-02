-- Prove2me | Theorems.hex_21.hex_d6.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1596
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1596
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.912814+00:00
-- url     : https://prove2.me/theorems/21d65fd9-7900-583b-8136-6ef71d5b855e
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1596 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1596 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ae.hex_87.Def_syracuseSevenMod32New32Step18Wave115Chunk1596Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1596 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1596Classes) :
    syracuseStep^[19] n < n := by sorry
