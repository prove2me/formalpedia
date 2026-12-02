-- Prove2me | Theorems.hex_3f.hex_90.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk993
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk993
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:14.754997+00:00
-- url     : https://prove2.me/theorems/3f90b333-f0d8-5b5b-871e-164d70575f76
-- title:
--   Syracuse 15-step descent, wave 85 chunk 993 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 993 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a7.hex_47.Def_syracuseSevenMod32New32Step18Wave85Chunk993Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk993 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk993Classes) :
    syracuseStep^[19] n < n := by sorry
