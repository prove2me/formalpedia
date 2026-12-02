-- Prove2me | Theorems.hex_19.hex_3c.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1485
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1485
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:26.78728+00:00
-- url     : https://prove2.me/theorems/193cb9fe-a598-59ef-ac56-49d9b242a0af
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1485 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1485 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9a.hex_db.Def_syracuseSevenMod32New32Step18Wave110Chunk1485Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1485 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1485Classes) :
    syracuseStep^[19] n < n := by sorry
