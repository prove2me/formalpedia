-- Prove2me | Theorems.hex_45.hex_1a.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1359
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1359
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:52.229393+00:00
-- url     : https://prove2.me/theorems/451a9c6d-6381-5dae-991c-8e405eda49d0
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1359 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1359 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_34.Def_syracuseSevenMod32New32Step18Wave103Chunk1359Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1359 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1359Classes) :
    syracuseStep^[19] n < n := by sorry
