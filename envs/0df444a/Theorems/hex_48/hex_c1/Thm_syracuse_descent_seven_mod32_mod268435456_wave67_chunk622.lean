-- Prove2me | Theorems.hex_48.hex_c1.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk622
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk622
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:56.298368+00:00
-- url     : https://prove2.me/theorems/48c1fa37-5428-509d-a9e5-b71b81027025
-- title:
--   Syracuse 15-step descent, wave 67 chunk 622 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 622 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f9.hex_b5.Def_syracuseSevenMod32New32Step18Wave67Chunk622Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk622 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk622Classes) :
    syracuseStep^[19] n < n := by sorry
