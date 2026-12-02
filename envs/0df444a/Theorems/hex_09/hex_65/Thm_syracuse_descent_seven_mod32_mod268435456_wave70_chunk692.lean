-- Prove2me | Theorems.hex_09.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk692
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk692
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.52416+00:00
-- url     : https://prove2.me/theorems/09657b0c-748f-5da7-9b72-cf1e48471e3a
-- title:
--   Syracuse 15-step descent, wave 70 chunk 692 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 692 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6f.hex_17.Def_syracuseSevenMod32New32Step18Wave70Chunk692Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk692 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk692Classes) :
    syracuseStep^[19] n < n := by sorry
