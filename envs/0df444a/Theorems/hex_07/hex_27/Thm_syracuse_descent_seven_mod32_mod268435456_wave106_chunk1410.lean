-- Prove2me | Theorems.hex_07.hex_27.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1410
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1410
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:56.089437+00:00
-- url     : https://prove2.me/theorems/07278640-0c23-587f-a187-44db5ebba4d8
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1410 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1410 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_05.Def_syracuseSevenMod32New32Step18Wave106Chunk1410Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1410 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1410Classes) :
    syracuseStep^[19] n < n := by sorry
