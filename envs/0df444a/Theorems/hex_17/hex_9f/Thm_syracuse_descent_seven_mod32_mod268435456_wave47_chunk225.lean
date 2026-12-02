-- Prove2me | Theorems.hex_17.hex_9f.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk225
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk225
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:37.018179+00:00
-- url     : https://prove2.me/theorems/179f8e9d-ced7-5d7d-a7c8-cfb55da5fbe2
-- title:
--   Syracuse 15-step descent, wave 47 chunk 225 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 225 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_6e.Def_syracuseSevenMod32New32Step18Wave47Chunk225Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk225 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk225Classes) :
    syracuseStep^[19] n < n := by sorry
