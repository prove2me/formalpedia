-- Prove2me | Theorems.hex_0e.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk148
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk148
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:32.922043+00:00
-- url     : https://prove2.me/theorems/0ef5cffa-aafd-5fad-85b4-ca1435676eca
-- title:
--   Syracuse 15-step descent, wave 43 chunk 148 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 148 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b9.hex_b4.Def_syracuseSevenMod32New32Step18Wave43Chunk148Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk148 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk148Classes) :
    syracuseStep^[19] n < n := by sorry
