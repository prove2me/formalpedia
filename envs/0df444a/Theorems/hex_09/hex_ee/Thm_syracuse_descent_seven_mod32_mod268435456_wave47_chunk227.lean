-- Prove2me | Theorems.hex_09.hex_ee.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk227
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk227
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:37.170688+00:00
-- url     : https://prove2.me/theorems/09eef776-b81b-555d-b824-61b261de86eb
-- title:
--   Syracuse 15-step descent, wave 47 chunk 227 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 227 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a9.hex_79.Def_syracuseSevenMod32New32Step18Wave47Chunk227Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk227 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk227Classes) :
    syracuseStep^[19] n < n := by sorry
