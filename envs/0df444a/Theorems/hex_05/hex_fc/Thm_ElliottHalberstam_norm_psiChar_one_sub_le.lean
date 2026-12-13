-- Prove2me | Theorems.hex_05.hex_fc.Thm_ElliottHalberstam_norm_psiChar_one_sub_le
-- name    : ElliottHalberstam.norm_psiChar_one_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:47:51.441473+00:00
-- url     : https://prove2.me/theorems/05fc8ffb-b83b-5a41-9023-4796ed82c4a9
-- title:
--   |ψ(x, χ₀) − ψ(x)| is at most the prime powers sharing a factor with q
-- statement:
--   For $q \in \mathbb{N}$, the principal character $\chi_0$ modulo $q$ and real $x$,
--   $$|\psi(x,\chi_0) - \psi(x)| \le \sum_{\substack{n \le x\\ (n,q)>1}}\Lambda(n) .$$
--
--   _Role:_ handles the principal character in the reduction to primitive characters.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Reduction.lean#L21-L34

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.norm_psiChar_one_sub_le (q : ℕ) (x : ℝ) :
    ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ ≤
      ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n := by sorry
