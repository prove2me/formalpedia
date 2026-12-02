-- Prove2me | Theorems.hex_44.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk29
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk29
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:08.069978+00:00
-- url     : https://prove2.me/theorems/4476a76f-e861-53ae-8a78-783a095ce4de
-- title:
--   Syracuse 15-step descent, wave 37 chunk 29 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 29 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_de.hex_a4.Def_syracuseSevenMod32New32Step18Wave37Chunk29Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk29 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk29Classes) :
    syracuseStep^[19] n < n := by sorry
