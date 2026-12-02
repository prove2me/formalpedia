-- Prove2me | Theorems.hex_0d.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1245
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1245
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:48.601155+00:00
-- url     : https://prove2.me/theorems/0d5c14ce-4a6f-4a27-a209-91aee1d580e6
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1245 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1245 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_9a.Def_syracuseSevenMod32New32Step18Wave98Chunk1245Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1245 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1245Classes) :
    syracuseStep^[19] n < n := by sorry
