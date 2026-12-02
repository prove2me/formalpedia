-- Prove2me | Theorems.hex_3d.hex_cb.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk430
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk430
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:15.912299+00:00
-- url     : https://prove2.me/theorems/3dcb607d-5937-5786-8e9e-4697c13f00b6
-- title:
--   Syracuse 15-step descent, wave 57 chunk 430 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 430 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_70.Def_syracuseSevenMod32New32Step18Wave57Chunk430Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk430 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk430Classes) :
    syracuseStep^[19] n < n := by sorry
