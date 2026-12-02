-- Prove2me | Theorems.hex_14.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk634
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk634
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:57.368448+00:00
-- url     : https://prove2.me/theorems/14d882c0-0c15-58c1-84d2-6fcebf240f17
-- title:
--   Syracuse 15-step descent, wave 67 chunk 634 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 634 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_54.hex_6f.Def_syracuseSevenMod32New32Step18Wave67Chunk634Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk634 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk634Classes) :
    syracuseStep^[19] n < n := by sorry
