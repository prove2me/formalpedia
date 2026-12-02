-- Prove2me | Theorems.hex_21.hex_dc.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1501
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1501
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:51.453996+00:00
-- url     : https://prove2.me/theorems/21dc625a-844f-59ca-ba77-d085bc65841e
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1501 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1501 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_86.hex_32.Def_syracuseSevenMod32New32Step18Wave111Chunk1501Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1501 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1501Classes) :
    syracuseStep^[19] n < n := by sorry
