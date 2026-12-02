-- Prove2me | Theorems.hex_48.hex_a1.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk444
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk444
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:37.867163+00:00
-- url     : https://prove2.me/theorems/48a18d29-8660-54dc-bf4a-edcb1bda88d9
-- title:
--   Syracuse 15-step descent, wave 58 chunk 444 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 444 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_c8.Def_syracuseSevenMod32New32Step18Wave58Chunk444Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk444 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk444Classes) :
    syracuseStep^[19] n < n := by sorry
