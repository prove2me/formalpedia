-- Prove2me | Theorems.hex_13.hex_30.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk628
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk628
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:56.970961+00:00
-- url     : https://prove2.me/theorems/1330274f-ee60-5369-850f-87c82299c5a3
-- title:
--   Syracuse 15-step descent, wave 67 chunk 628 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 628 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0c.hex_bc.Def_syracuseSevenMod32New32Step18Wave67Chunk628Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk628 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk628Classes) :
    syracuseStep^[19] n < n := by sorry
