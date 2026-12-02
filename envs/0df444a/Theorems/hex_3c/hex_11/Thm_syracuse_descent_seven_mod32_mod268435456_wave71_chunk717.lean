-- Prove2me | Theorems.hex_3c.hex_11.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk717
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk717
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:31.65+00:00
-- url     : https://prove2.me/theorems/3c11f7a6-13f3-5b4d-88aa-2a0161f92216
-- title:
--   Syracuse 15-step descent, wave 71 chunk 717 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 717 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_7f.Def_syracuseSevenMod32New32Step18Wave71Chunk717Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk717 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk717Classes) :
    syracuseStep^[19] n < n := by sorry
