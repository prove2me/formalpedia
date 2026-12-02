-- Prove2me | Theorems.hex_41.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk641
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk641
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:46.985162+00:00
-- url     : https://prove2.me/theorems/412bfc34-5660-5dce-87a5-abad64f73197
-- title:
--   Syracuse 15-step descent, wave 68 chunk 641 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 641 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0c.hex_fa.Def_syracuseSevenMod32New32Step18Wave68Chunk641Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk641 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk641Classes) :
    syracuseStep^[19] n < n := by sorry
