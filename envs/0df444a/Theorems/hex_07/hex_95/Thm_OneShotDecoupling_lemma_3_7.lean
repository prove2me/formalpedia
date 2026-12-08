-- Prove2me | Theorems.hex_07.hex_95.Thm_OneShotDecoupling_lemma_3_7
-- name    : OneShotDecoupling.lemma_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:25.083301+00:00
-- url     : https://prove2.me/theorems/07952864-c4e8-5a0a-a58f-64ce1f45ab04
-- title:
--   Lemma 3.7 — $\|M\|_1\le\sqrt{\operatorname{Tr}\sigma\cdot\operatorname{Tr}[\sigma^{-1/4}M\sigma^{-1/2}M^\dagger\sigma^{-1/4}]}$
-- statement:
--   For $M\in\mathcal L(\mathcal H_A)$ and positive definite $\sigma\in\mathcal P(\mathcal H_A)$, $\|M\|_1\le\sqrt{\operatorname{Tr}[\sigma]\cdot\operatorname{Tr}[\sigma^{-1/4}M\sigma^{-1/2}M^\dagger\sigma^{-1/4}]}$ (36); in particular, for Hermitian $M$, $\|M\|_1\le\sqrt{\operatorname{Tr}[\sigma]\cdot\operatorname{Tr}[(\sigma^{-1/4}M\sigma^{-1/4})^2]}$ (37).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - reading: σ ∈ P(H_A) with σ^{−1/4}, σ^{−1/2} → σ positive definite (σ.PosDef), powers by the functional calculus; reason: negative powers of σ are defined only for invertible σ; the proof (38) cancels σ^{1/4}σ^{−1/4}. Read with a generalized inverse on a singular σ the claim is false: A = C², M = |1⟩⟨1|, σ = |0⟩⟨0| gives ‖M‖₁ = 1 > 0. The only use, (40), takes the full-rank optimizers of H_2
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma 3.7, p. 12

import Mathlib
import Definitions.hex_35.hex_e8.Def_OneShotDecoupling_Basic

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma 3.7**, p. 12, (36)–(37). For `M ∈ L(H_A)` and `σ ∈ P(H_A)` positive definite,
`‖M‖₁ ≤ √(Tr[σ]·Tr[σ^{−1/4} M σ^{−1/2} M† σ^{−1/4}])`, and if `M` is Hermitian,
`‖M‖₁ ≤ √(Tr[σ]·Tr[(σ^{−1/4} M σ^{−1/4})²])`. -/
theorem lemma_3_7 {A : Type} [Fintype A] [DecidableEq A] (M σ : Matrix A A ℂ) (hσ : σ.PosDef) :
    WildeQIT.traceNorm M ≤ Real.sqrt (σ.trace.re *
        (rpowM σ (-1 / 4) * M * rpowM σ (-1 / 2) * Mᴴ * rpowM σ (-1 / 4)).trace.re) ∧
      (M.IsHermitian → WildeQIT.traceNorm M ≤ Real.sqrt (σ.trace.re *
        ((rpowM σ (-1 / 4) * M * rpowM σ (-1 / 4)) ^ 2).trace.re)) := by sorry

end OneShotDecoupling
