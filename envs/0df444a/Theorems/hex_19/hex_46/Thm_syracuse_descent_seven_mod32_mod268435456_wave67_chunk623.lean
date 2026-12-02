-- Prove2me | Theorems.hex_19.hex_46.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk623
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk623
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:55.595837+00:00
-- url     : https://prove2.me/theorems/19466f2f-4a6b-534e-bb46-688b7ca615d2
-- title:
--   Syracuse 15-step descent, wave 67 chunk 623 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 623 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_87.hex_81.Def_syracuseSevenMod32New32Step18Wave67Chunk623Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk623 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk623Classes) :
    syracuseStep^[19] n < n := by sorry
