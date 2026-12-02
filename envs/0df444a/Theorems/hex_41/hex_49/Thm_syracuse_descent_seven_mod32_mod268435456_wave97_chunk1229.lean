-- Prove2me | Theorems.hex_41.hex_49.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1229
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1229
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:28.353158+00:00
-- url     : https://prove2.me/theorems/4149fc98-eff7-5cbe-8828-6c30fadf6c53
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1229 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1229 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c7.hex_e1.Def_syracuseSevenMod32New32Step18Wave97Chunk1229Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1229 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1229Classes) :
    syracuseStep^[19] n < n := by sorry
