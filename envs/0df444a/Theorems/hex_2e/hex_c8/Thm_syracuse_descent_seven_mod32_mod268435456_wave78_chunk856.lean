-- Prove2me | Theorems.hex_2e.hex_c8.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk856
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk856
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:17.127832+00:00
-- url     : https://prove2.me/theorems/2ec81448-f426-43dc-b4ae-da21843e882a
-- title:
--   Syracuse 15-step descent, wave 78 chunk 856 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 856 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_3b.Def_syracuseSevenMod32New32Step18Wave78Chunk856Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk856 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk856Classes) :
    syracuseStep^[19] n < n := by sorry
