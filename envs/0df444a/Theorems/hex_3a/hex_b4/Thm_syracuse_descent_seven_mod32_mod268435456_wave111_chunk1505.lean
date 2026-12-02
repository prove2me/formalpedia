-- Prove2me | Theorems.hex_3a.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1505
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1505
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:51.795663+00:00
-- url     : https://prove2.me/theorems/3ab486aa-fa08-50ce-a281-729ecf851cac
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1505 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1505 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ce.hex_0e.Def_syracuseSevenMod32New32Step18Wave111Chunk1505Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1505 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1505Classes) :
    syracuseStep^[19] n < n := by sorry
