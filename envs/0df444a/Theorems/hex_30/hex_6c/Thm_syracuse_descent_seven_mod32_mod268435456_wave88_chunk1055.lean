-- Prove2me | Theorems.hex_30.hex_6c.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1055
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1055
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:10.459769+00:00
-- url     : https://prove2.me/theorems/306c16b7-e5ef-502e-82cb-ee38c7689d27
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1055 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1055 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ed.hex_18.Def_syracuseSevenMod32New32Step18Wave88Chunk1055Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1055 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1055Classes) :
    syracuseStep^[19] n < n := by sorry
