-- Prove2me | Theorems.hex_43.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk589
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk589
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:21.328274+00:00
-- url     : https://prove2.me/theorems/43e26b5b-8ab9-5cb1-a6f5-61a093b2c75b
-- title:
--   Syracuse 15-step descent, wave 65 chunk 589 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 589 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_87.hex_44.Def_syracuseSevenMod32New32Step18Wave65Chunk589Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk589 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk589Classes) :
    syracuseStep^[19] n < n := by sorry
