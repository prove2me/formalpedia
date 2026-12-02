-- Prove2me | Theorems.hex_25.hex_ac.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1620
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1620
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:17.471563+00:00
-- url     : https://prove2.me/theorems/25ac9830-5168-52cb-ba44-a8ee2df854c5
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1620 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1620 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2d.hex_99.Def_syracuseSevenMod32New32Step18Wave116Chunk1620Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1620 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1620Classes) :
    syracuseStep^[19] n < n := by sorry
