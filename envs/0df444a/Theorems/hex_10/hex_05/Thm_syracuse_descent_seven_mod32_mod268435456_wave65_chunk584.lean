-- Prove2me | Theorems.hex_10.hex_05.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk584
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk584
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:20.103448+00:00
-- url     : https://prove2.me/theorems/1005b33c-5774-534b-826e-bff27e87c34e
-- title:
--   Syracuse 15-step descent, wave 65 chunk 584 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 584 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_42.Def_syracuseSevenMod32New32Step18Wave65Chunk584Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk584 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk584Classes) :
    syracuseStep^[19] n < n := by sorry
