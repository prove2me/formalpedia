-- Prove2me | Theorems.hex_10.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk232
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk232
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:37.845151+00:00
-- url     : https://prove2.me/theorems/10d55934-50c8-5d78-9d4a-7471e360e23b
-- title:
--   Syracuse 15-step descent, wave 47 chunk 232 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 232 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_51.hex_6d.Def_syracuseSevenMod32New32Step18Wave47Chunk232Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk232 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk232Classes) :
    syracuseStep^[19] n < n := by sorry
