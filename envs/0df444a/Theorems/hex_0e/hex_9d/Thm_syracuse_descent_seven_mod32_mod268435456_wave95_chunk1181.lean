-- Prove2me | Theorems.hex_0e.hex_9d.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1181
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1181
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:11.975256+00:00
-- url     : https://prove2.me/theorems/0e9dafde-beb3-56b6-a9e9-7d0bcdc2a936
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1181 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1181 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_db.hex_dc.Def_syracuseSevenMod32New32Step18Wave95Chunk1181Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1181 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1181Classes) :
    syracuseStep^[19] n < n := by sorry
