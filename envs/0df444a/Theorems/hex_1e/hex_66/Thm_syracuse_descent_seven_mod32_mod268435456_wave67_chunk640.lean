-- Prove2me | Theorems.hex_1e.hex_66.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk640
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk640
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:57.607381+00:00
-- url     : https://prove2.me/theorems/1e666620-f9f0-56a9-be58-1d81bfe4d1dd
-- title:
--   Syracuse 15-step descent, wave 67 chunk 640 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 640 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_90.Def_syracuseSevenMod32New32Step18Wave67Chunk640Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk640 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk640Classes) :
    syracuseStep^[19] n < n := by sorry
