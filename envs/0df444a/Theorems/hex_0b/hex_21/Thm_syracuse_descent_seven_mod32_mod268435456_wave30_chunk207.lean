-- Prove2me | Theorems.hex_0b.hex_21.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk207
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk207
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:22.65216+00:00
-- url     : https://prove2.me/theorems/0b21fdc9-c9e7-5a56-9949-b940269e6fea
-- title:
--   Syracuse 15-step descent, wave 30 chunk 207 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 207 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_c6.Def_syracuseSevenMod32New30Step14Wave30Chunk207Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk207 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk207Classes) :
    syracuseStep^[15] n < n := by sorry
