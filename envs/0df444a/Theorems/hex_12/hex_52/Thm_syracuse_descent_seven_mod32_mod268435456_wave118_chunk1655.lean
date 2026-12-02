-- Prove2me | Theorems.hex_12.hex_52.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1655
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1655
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:06.993351+00:00
-- url     : https://prove2.me/theorems/1252de70-f635-5322-8e3d-8f0ec95fa286
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1655 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1655 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_ca.Def_syracuseSevenMod32New32Step18Wave118Chunk1655Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1655 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1655Classes) :
    syracuseStep^[19] n < n := by sorry
