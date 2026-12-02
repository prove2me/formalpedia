-- Prove2me | Theorems.hex_12.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1518
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1518
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:53.80117+00:00
-- url     : https://prove2.me/theorems/1276d4b4-dd3f-5cfb-b2b6-019a133950e8
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1518 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1518 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_93.Def_syracuseSevenMod32New32Step18Wave111Chunk1518Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1518 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1518Classes) :
    syracuseStep^[19] n < n := by sorry
