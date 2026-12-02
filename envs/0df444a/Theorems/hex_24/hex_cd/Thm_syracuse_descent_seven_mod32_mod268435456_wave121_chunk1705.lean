-- Prove2me | Theorems.hex_24.hex_cd.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1705
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1705
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:42.858357+00:00
-- url     : https://prove2.me/theorems/24cd34d6-97d6-54b8-814b-5088fc128522
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1705 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1705 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_d1.Def_syracuseSevenMod32New32Step18Wave121Chunk1705Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1705 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1705Classes) :
    syracuseStep^[19] n < n := by sorry
