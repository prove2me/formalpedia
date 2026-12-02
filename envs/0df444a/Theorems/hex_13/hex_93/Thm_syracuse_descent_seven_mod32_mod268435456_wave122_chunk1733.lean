-- Prove2me | Theorems.hex_13.hex_93.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1733
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1733
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.185775+00:00
-- url     : https://prove2.me/theorems/13936c0e-1e1c-557d-9894-b354056fda61
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1733 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1733 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_51.hex_f3.Def_syracuseSevenMod32New32Step18Wave122Chunk1733Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1733 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1733Classes) :
    syracuseStep^[19] n < n := by sorry
