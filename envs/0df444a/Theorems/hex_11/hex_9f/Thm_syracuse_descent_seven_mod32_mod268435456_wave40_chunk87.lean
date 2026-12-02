-- Prove2me | Theorems.hex_11.hex_9f.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk87
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk87
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.313235+00:00
-- url     : https://prove2.me/theorems/119fdc19-e526-538d-bcc3-d921b519aa90
-- title:
--   Syracuse 15-step descent, wave 40 chunk 87 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 87 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_26.Def_syracuseSevenMod32New32Step18Wave40Chunk87Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk87 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk87Classes) :
    syracuseStep^[19] n < n := by sorry
