-- Prove2me | Theorems.hex_35.hex_a4.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk953
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk953
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:58:59.984094+00:00
-- url     : https://prove2.me/theorems/35a439cf-5d11-58a0-96a9-1c59a73bb8a9
-- title:
--   Syracuse 15-step descent, wave 83 chunk 953 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 953 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_f1.Def_syracuseSevenMod32New32Step18Wave83Chunk953Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk953 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk953Classes) :
    syracuseStep^[19] n < n := by sorry
