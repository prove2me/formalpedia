-- Prove2me | Theorems.hex_02.hex_c6.Thm_Kozyakin2026_cond8_imp_cond2
-- name    : Kozyakin2026.cond8_imp_cond2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:57:31.956541+00:00
-- url     : https://prove2.me/theorems/02c6f908-ba97-5d79-9673-5217d4ca4e3a
-- title:
--   Consequence of Theorem 2: (8) implies the uniform boundedness principle (2)
-- statement:
--   For finite sets $\mathcal A,\mathcal B$ and any norm, if every $\{A_n\}$ admits $\{B_n\}$ with all tail products bounded, then there is one constant $C$ such that every $\{A_n\}$ admits $\{B_n\}$ with $\|A_nB_n\cdots A_1B_1\|\le C$ for all $n$.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), immediate from Theorem 2 (statement (9) with $m=1$); not stated separately in the paper

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem cond8_imp_cond2 {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (h𝒜 : 𝒜.Finite) (hℬ : ℬ.Finite) (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ)
    (h8 : Cond8 𝒜 ℬ nrm) : Cond2 𝒜 ℬ nrm := by sorry

end Kozyakin2026
