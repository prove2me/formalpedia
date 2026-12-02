-- Prove2me | Theorems.hex_44.hex_6d.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1605
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1605
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:16.05935+00:00
-- url     : https://prove2.me/theorems/446dcb90-9962-59a6-82a1-8aa9bf80e513
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1605 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1605 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_f6.Def_syracuseSevenMod32New32Step18Wave116Chunk1605Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1605 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1605Classes) :
    syracuseStep^[19] n < n := by sorry
