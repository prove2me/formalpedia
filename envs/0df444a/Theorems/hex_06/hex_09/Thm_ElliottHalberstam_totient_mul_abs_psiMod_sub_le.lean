-- Prove2me | Theorems.hex_06.hex_09.Thm_ElliottHalberstam_totient_mul_abs_psiMod_sub_le
-- name    : ElliottHalberstam.totient_mul_abs_psiMod_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:45:19.421268+00:00
-- url     : https://prove2.me/theorems/060948b3-959f-5887-ab78-c159c5035da8
-- title:
--   Character-sum bound for one residue class
-- statement:
--   For $q \ge 1$, real $x$ and a unit $a$ modulo $q$,
--   $$\varphi(q)\Big|\psi(x;q,a) - \frac{\psi(x)}{\varphi(q)}\Big| \le |\psi(x,\chi_0) - \psi(x)| + \sum_{\chi \ne \chi_0}|\psi(x,\chi)|,$$
--   where $\chi_0$ is the principal character modulo $q$ and $\psi(x,\chi) = \sum_{n\le x}\Lambda(n)\chi(n)$.
--
--   _Role:_ reduces the error term for one class to sums over characters.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/CharacterExpansion.lean#L50-L74

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.totient_mul_abs_psiMod_sub_le {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (q.totient : ℝ) * |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)| ≤
      ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ := by sorry
