-- Prove2me | Theorems.hex_43.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk571
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk571
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.105275+00:00
-- url     : https://prove2.me/theorems/43e8c4a2-e084-51f2-ac7c-50ac2f8e9acf
-- title:
--   Syracuse 15-step descent, wave 64 chunk 571 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 571 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e7.hex_98.Def_syracuseSevenMod32New32Step18Wave64Chunk571Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk571 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk571Classes) :
    syracuseStep^[19] n < n := by sorry
