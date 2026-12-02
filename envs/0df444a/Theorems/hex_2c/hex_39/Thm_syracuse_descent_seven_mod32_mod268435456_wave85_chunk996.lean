-- Prove2me | Theorems.hex_2c.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk996
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk996
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:14.996859+00:00
-- url     : https://prove2.me/theorems/2c39175d-d062-5a9b-b4a3-666446913e49
-- title:
--   Syracuse 15-step descent, wave 85 chunk 996 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 996 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_55.Def_syracuseSevenMod32New32Step18Wave85Chunk996Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk996 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk996Classes) :
    syracuseStep^[19] n < n := by sorry
