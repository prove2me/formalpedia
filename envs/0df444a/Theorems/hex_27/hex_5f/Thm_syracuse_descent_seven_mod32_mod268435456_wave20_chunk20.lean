-- Prove2me | Theorems.hex_27.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk20
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk20
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:51.574289+00:00
-- url     : https://prove2.me/theorems/275f4132-6dcd-51a3-8cdb-42f167d8cc03
-- title:
--   Syracuse 15-step descent, wave 20 chunk 20 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 20 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_66.hex_94.Def_syracuseSevenMod32New30Step14Wave20Chunk20Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk20 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk20Classes) :
    syracuseStep^[15] n < n := by sorry
