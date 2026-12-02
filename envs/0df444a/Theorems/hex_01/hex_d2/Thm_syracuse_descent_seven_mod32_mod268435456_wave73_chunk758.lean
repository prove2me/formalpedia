-- Prove2me | Theorems.hex_01.hex_d2.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk758
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk758
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:40.65468+00:00
-- url     : https://prove2.me/theorems/01d227b5-93a6-5a69-918e-0df7626d9102
-- title:
--   Syracuse 15-step descent, wave 73 chunk 758 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 758 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_ad.Def_syracuseSevenMod32New32Step18Wave73Chunk758Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk758 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk758Classes) :
    syracuseStep^[19] n < n := by sorry
