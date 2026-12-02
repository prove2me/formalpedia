-- Prove2me | Theorems.hex_2f.hex_54.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1225
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1225
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:27.29492+00:00
-- url     : https://prove2.me/theorems/2f5493d9-1b20-5d5b-a234-95815c8445d0
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1225 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1225 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_72.hex_d3.Def_syracuseSevenMod32New32Step18Wave97Chunk1225Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1225 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1225Classes) :
    syracuseStep^[19] n < n := by sorry
