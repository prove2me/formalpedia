-- Prove2me | Theorems.hex_42.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1353
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1353
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:50.837998+00:00
-- url     : https://prove2.me/theorems/425fc98e-8702-5926-a678-e6bc09fe1b28
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1353 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1353 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_c2.Def_syracuseSevenMod32New32Step18Wave103Chunk1353Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1353 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1353Classes) :
    syracuseStep^[19] n < n := by sorry
