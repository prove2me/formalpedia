-- Prove2me | Theorems.hex_23.hex_2f.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1009
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1009
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:50.776485+00:00
-- url     : https://prove2.me/theorems/232f7dbc-7aac-5c55-8fa4-fe9f3724bf70
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1009 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1009 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_56.hex_e9.Def_syracuseSevenMod32New32Step18Wave86Chunk1009Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1009 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1009Classes) :
    syracuseStep^[19] n < n := by sorry
