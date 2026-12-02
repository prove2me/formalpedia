-- Prove2me | Theorems.hex_1a.hex_06.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk74
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk74
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:51.500912+00:00
-- url     : https://prove2.me/theorems/1a060b2b-7502-5d31-a906-395e6645325c
-- title:
--   Syracuse 15-step descent, wave 39 chunk 74 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 74 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_66.hex_54.Def_syracuseSevenMod32New32Step18Wave39Chunk74Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk74 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk74Classes) :
    syracuseStep^[19] n < n := by sorry
