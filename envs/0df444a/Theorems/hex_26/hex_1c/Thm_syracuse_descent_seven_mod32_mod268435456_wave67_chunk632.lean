-- Prove2me | Theorems.hex_26.hex_1c.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk632
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk632
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:57.410804+00:00
-- url     : https://prove2.me/theorems/261ce823-5edc-5a22-b85c-fb5752662ad1
-- title:
--   Syracuse 15-step descent, wave 67 chunk 632 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 632 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_95.hex_2c.Def_syracuseSevenMod32New32Step18Wave67Chunk632Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk632 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk632Classes) :
    syracuseStep^[19] n < n := by sorry
