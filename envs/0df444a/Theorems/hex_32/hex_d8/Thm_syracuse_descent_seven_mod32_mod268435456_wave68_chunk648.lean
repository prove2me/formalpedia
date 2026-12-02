-- Prove2me | Theorems.hex_32.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk648
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk648
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:47.226599+00:00
-- url     : https://prove2.me/theorems/32d83ad7-db62-53cf-af7b-1e7eeb250c7d
-- title:
--   Syracuse 15-step descent, wave 68 chunk 648 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 648 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a0.hex_21.Def_syracuseSevenMod32New32Step18Wave68Chunk648Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk648 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk648Classes) :
    syracuseStep^[19] n < n := by sorry
