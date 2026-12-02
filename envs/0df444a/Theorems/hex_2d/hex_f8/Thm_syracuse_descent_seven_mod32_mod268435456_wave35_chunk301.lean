-- Prove2me | Theorems.hex_2d.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk301
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk301
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:25.714669+00:00
-- url     : https://prove2.me/theorems/2df870a1-7aaf-5dbd-a19a-ad5de454c811
-- title:
--   Syracuse 15-step descent, wave 35 chunk 301 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 301 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e7.hex_10.Def_syracuseSevenMod32New30Step14Wave35Chunk301Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk301 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk301Classes) :
    syracuseStep^[15] n < n := by sorry
