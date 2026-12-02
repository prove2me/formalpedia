-- Prove2me | Theorems.hex_15.hex_b7.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1091
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1091
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:44.242156+00:00
-- url     : https://prove2.me/theorems/15b79bbf-a2f1-53c7-aaf1-ab215c08832c
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1091 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1091 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e2.hex_8b.Def_syracuseSevenMod32New32Step18Wave90Chunk1091Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1091 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1091Classes) :
    syracuseStep^[19] n < n := by sorry
