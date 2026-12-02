-- Prove2me | Theorems.hex_1d.hex_ad.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1231
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1231
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:29.42917+00:00
-- url     : https://prove2.me/theorems/1dad646f-324f-5ba1-81ad-e2b7f9c3c3c1
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1231 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1231 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_14.hex_af.Def_syracuseSevenMod32New32Step18Wave97Chunk1231Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1231 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1231Classes) :
    syracuseStep^[19] n < n := by sorry
