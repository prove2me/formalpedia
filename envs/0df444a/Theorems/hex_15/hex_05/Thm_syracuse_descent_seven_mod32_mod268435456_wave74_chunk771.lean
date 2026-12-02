-- Prove2me | Theorems.hex_15.hex_05.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk771
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk771
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:11.054282+00:00
-- url     : https://prove2.me/theorems/15050bfd-6636-5b15-bb3d-47ce3c3774b7
-- title:
--   Syracuse 15-step descent, wave 74 chunk 771 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 771 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_99.hex_95.Def_syracuseSevenMod32New32Step18Wave74Chunk771Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk771 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk771Classes) :
    syracuseStep^[19] n < n := by sorry
