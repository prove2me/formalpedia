-- Prove2me | Theorems.hex_16.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1460
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1460
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:28.105526+00:00
-- url     : https://prove2.me/theorems/1639cd21-d867-5f04-a8aa-20b702b61e98
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1460 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1460 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_0e.Def_syracuseSevenMod32New32Step18Wave108Chunk1460Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1460 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1460Classes) :
    syracuseStep^[19] n < n := by sorry
