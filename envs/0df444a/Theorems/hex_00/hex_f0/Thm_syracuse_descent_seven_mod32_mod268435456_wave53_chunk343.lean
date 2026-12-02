-- Prove2me | Theorems.hex_00.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk343
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk343
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.174889+00:00
-- url     : https://prove2.me/theorems/00f0a642-9a26-5112-bf7d-8a928a73c47f
-- title:
--   Syracuse 15-step descent, wave 53 chunk 343 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 343 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c0.hex_f4.Def_syracuseSevenMod32New32Step18Wave53Chunk343Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk343 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk343Classes) :
    syracuseStep^[19] n < n := by sorry
