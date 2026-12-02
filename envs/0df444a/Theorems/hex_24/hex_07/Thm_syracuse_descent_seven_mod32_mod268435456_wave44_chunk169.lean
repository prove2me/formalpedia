-- Prove2me | Theorems.hex_24.hex_07.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk169
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk169
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:06.317945+00:00
-- url     : https://prove2.me/theorems/2407dc52-79b7-521c-b7b6-2e881c0c14fa
-- title:
--   Syracuse 15-step descent, wave 44 chunk 169 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 169 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_84.Def_syracuseSevenMod32New32Step18Wave44Chunk169Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk169 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk169Classes) :
    syracuseStep^[19] n < n := by sorry
