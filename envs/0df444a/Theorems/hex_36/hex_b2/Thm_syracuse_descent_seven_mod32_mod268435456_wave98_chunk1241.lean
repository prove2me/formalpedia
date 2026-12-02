-- Prove2me | Theorems.hex_36.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1241
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1241
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:47.807337+00:00
-- url     : https://prove2.me/theorems/36b20565-8c89-5399-97cc-3db72cb17019
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1241 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1241 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_fd.Def_syracuseSevenMod32New32Step18Wave98Chunk1241Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1241 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1241Classes) :
    syracuseStep^[19] n < n := by sorry
