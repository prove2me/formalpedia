-- Prove2me | Theorems.hex_44.hex_3e.Thm_Cao2026_thm12
-- name    : Cao2026.thm12
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:48:06.692132+00:00
-- url     : https://prove2.me/theorems/443edbd4-1abf-5ec0-84b2-e7cd57fa5293
-- title:
--   Theorem 1.2: $\mathrm{RDIEP}_n\not\subseteq\mathrm{SNIEP}_n$ for $n=5$ and $n\ge7$
-- statement:
--   For $n=5$ and every $n\ge7$ some $n$-tuple is in $\mathrm{RDIEP}_n$ but not in $\mathrm{SNIEP}_n$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Theorem 1.2

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem thm12 (n : ℕ) (hn : n = 5 ∨ 7 ≤ n) : ∃ Λ : Fin n → ℝ, Λ ∈ RDIEP n ∧ Λ ∉ SNIEP n := by sorry

end Cao2026
