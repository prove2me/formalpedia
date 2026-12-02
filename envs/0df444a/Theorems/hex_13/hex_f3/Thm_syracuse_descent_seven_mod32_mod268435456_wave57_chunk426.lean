-- Prove2me | Theorems.hex_13.hex_f3.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk426
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk426
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.336185+00:00
-- url     : https://prove2.me/theorems/13f3e37e-5166-58ef-8287-9b67c42d796a
-- title:
--   Syracuse 15-step descent, wave 57 chunk 426 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 426 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_78.Def_syracuseSevenMod32New32Step18Wave57Chunk426Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk426 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk426Classes) :
    syracuseStep^[19] n < n := by sorry
