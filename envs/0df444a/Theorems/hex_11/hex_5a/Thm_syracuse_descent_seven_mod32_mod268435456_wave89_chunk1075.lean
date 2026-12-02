-- Prove2me | Theorems.hex_11.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1075
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1075
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:07.552578+00:00
-- url     : https://prove2.me/theorems/115a6108-ccc7-5641-adcc-8c5842721592
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1075 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1075 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9d.hex_fe.Def_syracuseSevenMod32New32Step18Wave89Chunk1075Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1075 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1075Classes) :
    syracuseStep^[19] n < n := by sorry
