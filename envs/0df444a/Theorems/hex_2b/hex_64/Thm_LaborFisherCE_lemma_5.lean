-- Prove2me | Theorems.hex_2b.hex_64.Thm_LaborFisherCE_lemma_5
-- name    : LaborFisherCE.lemma_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:38:40.213596+00:00
-- url     : https://prove2.me/theorems/2b643b89-963d-51a8-acff-eacb86b23e1a
-- title:
--   Lemma 5 — zero-sum reals satisfy Σ y_ℓ² ≤ k(k−1)(max y_ℓ)²
-- statement:
--   For every $k\ge2$ and reals $y_1,\dots,y_k$ with $\sum_\ell y_\ell=0$: $\sum_\ell y_\ell^2\le k(k-1)\,(\max_\ell y_\ell)^2$.
--
--   Differences from the source:
--   - encoding: max_{ℓ∈[k]} y_ℓ → a real M with y_ℓ ≤ M for all ℓ and y_ℓ = M for some ℓ; reason: this is the maximum of finitely many reals
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Lemma 5, p. 14

import Mathlib

/-!
# Lemma 5 — a sum of squares of zero-sum reals is at most `k(k−1)` times the squared maximum

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Lemma 5, p. 14.

**Formalization Note.** The reals are `y : Fin k → ℝ` with `k ≥ 2`; `max_ℓ y_ℓ` is passed as a
value `M` that bounds every `y_ℓ` and is attained (`∃ ℓ, y ℓ = M`), which is exactly the
maximum of finitely many reals. `k(k − 1)` is computed in `ℝ`.
-/

namespace LaborFisherCE

open Finset

/-- **Lemma 5** (arXiv:2606.15060v1, p. 14): for `k ≥ 2` reals with `Σ_ℓ y_ℓ = 0`,
`Σ_ℓ y_ℓ² ≤ k(k − 1)(max_ℓ y_ℓ)²`. -/
theorem lemma_5 (k : ℕ) (hk : 2 ≤ k) (y : Fin k → ℝ) (hsum : ∑ ℓ, y ℓ = 0) (M : ℝ)
    (hMle : ∀ ℓ, y ℓ ≤ M) (hMat : ∃ ℓ, y ℓ = M) :
    ∑ ℓ, (y ℓ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - 1) * M ^ 2 := by sorry

end LaborFisherCE
