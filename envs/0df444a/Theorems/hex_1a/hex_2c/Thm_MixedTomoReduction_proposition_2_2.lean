-- Prove2me | Theorems.hex_1a.hex_2c.Thm_MixedTomoReduction_proposition_2_2
-- name    : MixedTomoReduction.proposition_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:39:41.470785+00:00
-- url     : https://prove2.me/theorems/1a2c6754-dd75-50fd-9ef7-2b7d7fbbc658
-- title:
--   Product of Jucys–Murphy elements
-- statement:
--   Let $n\ge1$ and let $X_1=0$, $X_i=(1,i)+\dots+(i-1,i)$ be the Jucys–Murphy elements of the group algebra $\mathbb C[S_n]$. Then
--   $$(e+X_n)(e+X_{n-1})\cdots(e+X_1)=\sum_{\pi\in S_n}\pi .$$
--
--   This identity is what makes the symmetric projector recursive (Proposition 2.6) and drives the moment-operator computations of Section 5.
--
--   Differences from the source:
--   - encoding: registers 1, …, n and X_i → registers 0, …, n−1 and jm n ⟨i−1, _⟩; reason: Lean indexes from 0; no instance changes
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 15, Proposition 2.2

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Proposition 2.2 (p. 15): `(e + Xₙ) ⋯ (e + X₁) = Σ_{π ∈ Sₙ} π`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem proposition_2_2 (n : ℕ) (hn : 1 ≤ n) : jmProduct n = symSum n := by sorry

end MixedTomoReduction
