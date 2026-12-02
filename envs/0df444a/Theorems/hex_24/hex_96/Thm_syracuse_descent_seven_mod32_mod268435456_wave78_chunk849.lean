-- Prove2me | Theorems.hex_24.hex_96.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk849
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk849
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:14.162808+00:00
-- url     : https://prove2.me/theorems/2496cb06-ca2a-55da-a624-4d530a158c05
-- title:
--   Syracuse 15-step descent, wave 78 chunk 849 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 849 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_39.hex_66.Def_syracuseSevenMod32New32Step18Wave78Chunk849Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk849 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk849Classes) :
    syracuseStep^[19] n < n := by sorry
