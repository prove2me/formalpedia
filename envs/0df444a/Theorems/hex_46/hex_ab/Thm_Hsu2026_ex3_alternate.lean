-- Prove2me | Theorems.hex_46.hex_ab.Thm_Hsu2026_ex3_alternate
-- name    : Hsu2026.ex3_alternate
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:22:47.357619+00:00
-- url     : https://prove2.me/theorems/46ab9a3a-d254-515a-9a3f-d6bc77175c10
-- title:
--   Example 3: no common mixing subpattern (47)
-- statement:
--   Any stochastic 3 x 3 matrix whose support lies in the pattern [[0,1,0],[1,0,0],[1,1,0]] makes states one and two alternate: rows one and two of every power have disjoint supports.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Example 3, (47)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem ex3_alternate (M : Mat 3) (hM : IsStochastic M)
    (hsupp : M 0 0 = 0 ∧ M 0 2 = 0 ∧ M 1 1 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = 0) (k : ℕ) (l : Fin 3) :
    ¬ (0 < (M ^ k) 0 l ∧ 0 < (M ^ k) 1 l) := by sorry

end Hsu2026
