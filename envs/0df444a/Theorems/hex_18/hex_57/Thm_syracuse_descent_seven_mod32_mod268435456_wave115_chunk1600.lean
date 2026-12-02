-- Prove2me | Theorems.hex_18.hex_57.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1600
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1600
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:13.496045+00:00
-- url     : https://prove2.me/theorems/18570ff7-70b2-545c-96fd-2ec21f98743b
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1600 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1600 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_65.hex_7a.Def_syracuseSevenMod32New32Step18Wave115Chunk1600Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1600 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1600Classes) :
    syracuseStep^[19] n < n := by sorry
