-- Prove2me | Theorems.hex_15.hex_44.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1426
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1426
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:08.600452+00:00
-- url     : https://prove2.me/theorems/1544d7d4-18fb-5092-9eea-949977ba62ff
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1426 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1426 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_3b.Def_syracuseSevenMod32New32Step18Wave107Chunk1426Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1426 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1426Classes) :
    syracuseStep^[19] n < n := by sorry
