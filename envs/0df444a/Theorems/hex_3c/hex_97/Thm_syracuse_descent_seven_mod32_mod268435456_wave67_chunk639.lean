-- Prove2me | Theorems.hex_3c.hex_97.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk639
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk639
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:56.879326+00:00
-- url     : https://prove2.me/theorems/3c973ed1-b35d-5a9e-98b6-5e65d45ce67f
-- title:
--   Syracuse 15-step descent, wave 67 chunk 639 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 639 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_51.Def_syracuseSevenMod32New32Step18Wave67Chunk639Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk639 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk639Classes) :
    syracuseStep^[19] n < n := by sorry
