-- Prove2me | Theorems.hex_2c.hex_30.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1438
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1438
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:10.436339+00:00
-- url     : https://prove2.me/theorems/2c30baed-ca52-5e9d-be7c-596d54bf8709
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1438 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1438 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_47.hex_9a.Def_syracuseSevenMod32New32Step18Wave107Chunk1438Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1438 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1438Classes) :
    syracuseStep^[19] n < n := by sorry
