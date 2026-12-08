-- Prove2me | Theorems.hex_1b.hex_10.Thm_OneShotDecoupling_lemma_3_6
-- name    : OneShotDecoupling.lemma_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:25.650337+00:00
-- url     : https://prove2.me/theorems/1b105803-8e7d-529c-b5f6-8dcaf49429c5
-- title:
--   Lemma 3.6 — $1/|A|\le\operatorname{Tr}[\xi_{AB}^2]/\operatorname{Tr}[\xi_B^2]\le|A|$
-- statement:
--   For $\xi_{AB}\in\mathcal P(\mathcal H_{AB})$, $\frac1{|A|}\le\operatorname{Tr}[\xi_{AB}^2]/\operatorname{Tr}[\xi_B^2]\le|A|$, stated cross-multiplied: $\operatorname{Tr}[\xi_B^2]\le|A|\operatorname{Tr}[\xi_{AB}^2]$ and $\operatorname{Tr}[\xi_{AB}^2]\le|A|\operatorname{Tr}[\xi_B^2]$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - generalization: the ratio bounds 1/|A| ≤ Tr[ξ_AB²]/Tr[ξ_B²] ≤ |A| for ξ_AB ∈ P(H_AB) → the cross-multiplied inequalities, for every PSD ξ including ξ = 0; reason: for ξ ≠ 0, Tr[ξ_B²] > 0 and the two forms are equivalent; at ξ = 0 the printed ratio is 0/0 and the cross-multiplied form holds trivially, so it specializes to the source claim
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma 3.6, p. 11

import Mathlib
import Definitions.hex_35.hex_e8.Def_OneShotDecoupling_Basic

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma 3.6**, p. 11, (33). For `ξ_AB ∈ P(H_AB)`, `1/|A| ≤ Tr[ξ_AB²]/Tr[ξ_B²] ≤ |A|`, stated
cross-multiplied: `Tr[ξ_B²] ≤ |A|·Tr[ξ_AB²]` and `Tr[ξ_AB²] ≤ |A|·Tr[ξ_B²]`. -/
theorem lemma_3_6 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ξ : Matrix (A × B) (A × B) ℂ) (hξ : ξ.PosSemidef) :
    ((QFairEx.ptraceLeft ξ) ^ 2).trace.re ≤ (Fintype.card A : ℝ) * (ξ ^ 2).trace.re ∧
      (ξ ^ 2).trace.re ≤ (Fintype.card A : ℝ) * ((QFairEx.ptraceLeft ξ) ^ 2).trace.re := by sorry

end OneShotDecoupling
