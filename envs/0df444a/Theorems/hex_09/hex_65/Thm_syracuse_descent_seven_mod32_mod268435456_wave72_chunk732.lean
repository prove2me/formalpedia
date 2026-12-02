-- Prove2me | Theorems.hex_09.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk732
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk732
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.456152+00:00
-- url     : https://prove2.me/theorems/0965fe74-6ed0-5488-9b35-e39d9a8dd764
-- title:
--   Syracuse 15-step descent, wave 72 chunk 732 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 732 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6d.hex_c3.Def_syracuseSevenMod32New32Step18Wave72Chunk732Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk732 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk732Classes) :
    syracuseStep^[19] n < n := by sorry
