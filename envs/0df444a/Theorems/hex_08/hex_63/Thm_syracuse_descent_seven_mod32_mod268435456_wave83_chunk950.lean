-- Prove2me | Theorems.hex_08.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk950
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk950
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.026095+00:00
-- url     : https://prove2.me/theorems/08631c6b-636d-5a21-9f05-b7c03c812d15
-- title:
--   Syracuse 15-step descent, wave 83 chunk 950 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 950 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_cc.Def_syracuseSevenMod32New32Step18Wave83Chunk950Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk950 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk950Classes) :
    syracuseStep^[19] n < n := by sorry
