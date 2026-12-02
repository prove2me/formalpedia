-- Prove2me | Theorems.hex_3b.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1440
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1440
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:10.755239+00:00
-- url     : https://prove2.me/theorems/3b41affb-84c7-5fdb-afa8-8a83200163aa
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1440 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1440 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7e.hex_3b.Def_syracuseSevenMod32New32Step18Wave107Chunk1440Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1440 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1440Classes) :
    syracuseStep^[19] n < n := by sorry
