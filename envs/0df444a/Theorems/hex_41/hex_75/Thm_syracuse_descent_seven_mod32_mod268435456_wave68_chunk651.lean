-- Prove2me | Theorems.hex_41.hex_75.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk651
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk651
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:47.324371+00:00
-- url     : https://prove2.me/theorems/41758e48-8315-5e35-9f2b-46422917b0cc
-- title:
--   Syracuse 15-step descent, wave 68 chunk 651 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 651 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_83.Def_syracuseSevenMod32New32Step18Wave68Chunk651Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk651 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk651Classes) :
    syracuseStep^[19] n < n := by sorry
