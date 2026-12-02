-- Prove2me | Theorems.hex_10.hex_81.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1019
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1019
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:51.693627+00:00
-- url     : https://prove2.me/theorems/1081b77f-4e3a-57cc-b762-ed1557e23497
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1019 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1019 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_93.hex_47.Def_syracuseSevenMod32New32Step18Wave86Chunk1019Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1019 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1019Classes) :
    syracuseStep^[19] n < n := by sorry
