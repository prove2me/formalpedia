-- Prove2me | Theorems.hex_16.hex_2c.Thm_QTimeLock_corollary_5_2
-- name    : QTimeLock.corollary_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:04.649877+00:00
-- url     : https://prove2.me/theorems/162cad36-34f6-5033-9044-92a7461128fd
-- title:
--   Corollary 5.2 — $\|\sum_{i\le m}P_i\|_\infty\le 1+(m-1)\varepsilon$ for nearly orthogonal rank-one projectors
-- statement:
--   Let $P_i=|\psi_i\rangle\langle\psi_i|$, for $i\in[m]$, be rank-one projectors ($\psi_i$ unit vectors of a complex Hilbert space) satisfying
--   $$\max_{i\neq j}|\langle\psi_i|\psi_j\rangle|\le\varepsilon .$$
--   Then the operator norm satisfies
--   $$\Big\|\sum_{i=1}^mP_i\Big\|_\infty\ \le\ 1+(m-1)\varepsilon .$$
--
--   This is the norm bound behind the list-one-wayness lemma (Lemma 5.3).
--
--   Differences from the source:
--   - encoding: i ∈ [m] (m unrestricted) → m ≥ 1; reason: at m = 0 there are no projectors and the maximum over i ≠ j ranges over the empty set, so the hypothesis is undefined; read vacuously, the bound would fail (m = 0, ε = 2 gives 0 ≤ −1)
--   - reading: rank-one projectors on an unspecified space H → ψᵢ unit vectors of a complex Hilbert space E, ‖·‖_∞ the operator norm on E; reason: Lemma 5.1 is stated for positive operators on a Hilbert space H
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 17, Corollary 5.2

import Mathlib

set_option autoImplicit false

namespace QTimeLock

/-- **Corollary 5.2** (arXiv:2609.38894v1, p. 17). Let `Pᵢ = |ψᵢ⟩⟨ψᵢ|`, `i ∈ [m]`, be rank-one
projectors (`ψᵢ` unit vectors of a complex Hilbert space) with `max_{i≠j} |⟨ψᵢ|ψⱼ⟩| ≤ ε`. Then
`‖∑_{i=1}^m Pᵢ‖_∞ ≤ 1 + (m − 1)ε` (operator norm). -/
theorem corollary_5_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (m : ℕ) (hm : 1 ≤ m) (ψ : Fin m → E) (hψ : ∀ i, ‖ψ i‖ = 1) (ε : ℝ)
    (hε : ∀ i j, i ≠ j → ‖inner ℂ (ψ i) (ψ j)‖ ≤ ε) :
    ‖∑ i, InnerProductSpace.rankOne ℂ (ψ i) (ψ i)‖ ≤ 1 + ((m : ℝ) - 1) * ε := by sorry

end QTimeLock
