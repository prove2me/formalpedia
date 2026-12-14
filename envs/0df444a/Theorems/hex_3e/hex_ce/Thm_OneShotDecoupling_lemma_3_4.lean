-- Prove2me | Theorems.hex_3e.hex_ce.Thm_OneShotDecoupling_lemma_3_4
-- name    : OneShotDecoupling.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:25.541019+00:00
-- url     : https://prove2.me/theorems/3ece1f30-c4d5-566b-b497-358c4eed26c3
-- title:
--   Lemma 3.4 — $\operatorname{Tr}[(M\otimes N)F]=\operatorname{Tr}[MN]$
-- statement:
--   For $M,N\in\mathcal L(\mathcal H_A)$, $\operatorname{Tr}[(M\otimes N)F]=\operatorname{Tr}[MN]$, where $F$ swaps the two copies of the $A$ subsystem.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Lemma 3.4, p. 10

import Mathlib
import Definitions.hex_35.hex_e8.Def_OneShotDecoupling_Basic

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Lemma 3.4**, p. 10. For `M, N ∈ L(H_A)`, `Tr[(M ⊗ N) F] = Tr[M N]`, where `F` swaps the two
copies of the `A` subsystem. -/
theorem lemma_3_4 {A : Type} [Fintype A] [DecidableEq A] (M N : Matrix A A ℂ) :
    ((M ⊗ₖ N) * swapOp A).trace = (M * N).trace := by sorry

end OneShotDecoupling
