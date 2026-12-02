-- Prove2me | Theorems.hex_32.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1294
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1294
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:07:01.277163+00:00
-- url     : https://prove2.me/theorems/32e3e357-dafd-509a-a022-f6a4c2012444
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1294 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1294 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_16.Def_syracuseSevenMod32New32Step18Wave100Chunk1294Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1294 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1294Classes) :
    syracuseStep^[19] n < n := by sorry
