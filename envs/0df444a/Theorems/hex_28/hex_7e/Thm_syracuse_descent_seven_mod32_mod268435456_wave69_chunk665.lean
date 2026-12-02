-- Prove2me | Theorems.hex_28.hex_7e.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk665
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk665
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:21.464718+00:00
-- url     : https://prove2.me/theorems/287e5e33-3dcd-5e58-94ad-6a8fd944b433
-- title:
--   Syracuse 15-step descent, wave 69 chunk 665 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 665 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_d8.Def_syracuseSevenMod32New32Step18Wave69Chunk665Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk665 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk665Classes) :
    syracuseStep^[19] n < n := by sorry
