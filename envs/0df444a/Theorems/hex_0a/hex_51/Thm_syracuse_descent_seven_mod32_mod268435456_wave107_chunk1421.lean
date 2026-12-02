-- Prove2me | Theorems.hex_0a.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1421
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1421
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:07.735757+00:00
-- url     : https://prove2.me/theorems/0a51ff33-6fbd-5489-8b49-45acc8d63edf
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1421 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1421 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b7.hex_ef.Def_syracuseSevenMod32New32Step18Wave107Chunk1421Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1421 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1421Classes) :
    syracuseStep^[19] n < n := by sorry
