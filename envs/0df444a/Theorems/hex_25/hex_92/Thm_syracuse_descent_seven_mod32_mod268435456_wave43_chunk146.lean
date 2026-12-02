-- Prove2me | Theorems.hex_25.hex_92.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk146
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk146
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:32.32497+00:00
-- url     : https://prove2.me/theorems/2592d173-3f13-56e5-bbdf-24b413ee3622
-- title:
--   Syracuse 15-step descent, wave 43 chunk 146 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 146 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_34.hex_63.Def_syracuseSevenMod32New32Step18Wave43Chunk146Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk146 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk146Classes) :
    syracuseStep^[19] n < n := by sorry
