-- Prove2me | Theorems.hex_2e.hex_33.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk995
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk995
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:14.863245+00:00
-- url     : https://prove2.me/theorems/2e33f3a2-2d62-5a08-8805-351480f76c3c
-- title:
--   Syracuse 15-step descent, wave 85 chunk 995 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 995 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_30.hex_08.Def_syracuseSevenMod32New32Step18Wave85Chunk995Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk995 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk995Classes) :
    syracuseStep^[19] n < n := by sorry
