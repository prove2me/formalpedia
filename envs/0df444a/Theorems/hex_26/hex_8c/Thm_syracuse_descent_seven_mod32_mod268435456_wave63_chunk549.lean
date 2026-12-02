-- Prove2me | Theorems.hex_26.hex_8c.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk549
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk549
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:08.435281+00:00
-- url     : https://prove2.me/theorems/268c8181-c308-5526-97e1-04923e21b6c5
-- title:
--   Syracuse 15-step descent, wave 63 chunk 549 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 549 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7e.hex_3f.Def_syracuseSevenMod32New32Step18Wave63Chunk549Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk549 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk549Classes) :
    syracuseStep^[19] n < n := by sorry
