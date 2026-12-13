-- Prove2me | Theorems.hex_0e.hex_68.Thm_CatalyticLorenzRE_eq_6_7
-- name    : CatalyticLorenzRE.eq_6_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:49.286528+00:00
-- url     : https://prove2.me/theorems/0e68ef49-e7c2-5b81-8095-47a713c8d67f
-- title:
--   Eqs. (6)-(7) — guessing probability via the hockey-stick curve; Lorenz order = curve domination
-- statement:
--   **Eqs. (6)-(7).** For every pair of finite-dimensional states $A=(\rho,\sigma)$ (no support condition) and $0<t<1$, $P^{(t)}_{\rm guess}(A)=1-t+t\,h_A((1-t)/t)$. Consequently, for pairs $A,B$ of states of possibly different dimensions, $A\succ_LB$ (the guessing order (2), all $t\in[0,1]$) iff $h_A(\gamma)\ge h_B(\gamma)$ for all $\gamma\ge0$.
--
--   Differences from the source:
--   - generalization: pairs of finite-dimensional states, under the standing support condition supp ρ ⊆ supp σ of p. 3 → `Pair` with `IsState` (density matrices of any finite dimension, no support condition); reason: (6) and (7) hold for every pair of states (the brief records "no support condition needed"); the statement specializes to the support-condition pairs, and ι = Fin d gives every dimension
--   - encoding: max over effects 0 ⩽ Λ ⩽ I in (1) → real `sSup` over the effect set; reason: the set of values is nonempty and bounded for states, and the maximum is attained (compact effect set), so the supremum is the maximum
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Eqs. (6)-(7), p. 3

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Eqs. (6)-(7)** (arXiv:2607.01712v4, Eqs. (6)-(7), p. 3). For every pair of states (no support
condition) and `0 < t < 1`, `P^(t)_guess(A) = 1 - t + t h_A((1-t)/t)`; consequently `A ≻_L B` (the
guessing order (2)) iff `h_A(γ) ⩾ h_B(γ)` for all `γ ⩾ 0`, for pairs of possibly different
dimensions. -/
theorem eq_6_7 :
    (∀ A : Pair, A.IsState → ∀ t : ℝ, 0 < t → t < 1 →
      A.pguess t = 1 - t + t * A.hockey ((1 - t) / t)) ∧
    (∀ A B : Pair, A.IsState → B.IsState →
      (LorenzGE A B ↔ ∀ γ : ℝ, 0 ≤ γ → B.hockey γ ≤ A.hockey γ)) := by sorry

end CatalyticLorenzRE
