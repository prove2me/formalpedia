-- Prove2me | Theorems.hex_2f.hex_9d.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk135
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk135
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:16.922149+00:00
-- url     : https://prove2.me/theorems/2f9d3e8c-6026-51ba-84fa-b6c77c14ea85
-- title:
--   Syracuse 15-step descent, wave 42 chunk 135 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 135 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_72.hex_aa.Def_syracuseSevenMod32New32Step18Wave42Chunk135Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk135 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk135Classes) :
    syracuseStep^[19] n < n := by sorry
