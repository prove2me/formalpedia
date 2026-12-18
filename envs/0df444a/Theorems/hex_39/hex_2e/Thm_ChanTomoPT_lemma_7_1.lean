-- Prove2me | Theorems.hex_39.hex_2e.Thm_ChanTomoPT_lemma_7_1
-- name    : ChanTomoPT.lemma_7_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:52.814008+00:00
-- url     : https://prove2.me/theorems/392ea37f-fc9a-5b8f-9ed9-e2b7fd11f878
-- title:
--   Lemma 7.1 — tr((E_g ρ(g)Xρ(g)⁻¹)⁻¹ X) ≤ dim H
-- statement:
--   Let $G$ be a compact Lie group acting on a finite-dimensional Hilbert space $H$ by $\rho$, and $X\ge0$. Then $\operatorname{tr}\big((\mathbb E_{g\sim G}[\rho(g)X\rho(g)^{-1}])^{-1}X\big)\le\dim H$, the expectation over Haar measure and $(\cdot)^{-1}$ the pseudo-inverse.
--
--   Differences from the source:
--   - generalization: compact Lie group → compact topological group with a Haar probability measure; reason: every compact Lie group is one; the proof uses only Haar invariance
--   - reading: an action ρ on H → a continuous unitary representation ρ : G →* U(m); reason: the proof uses ρ(g)⁻¹ = ρ(g)† and continuity for the Haar integral
--   - encoding: H finite-dimensional, matrix-valued expectation → H = ℂ^m, entrywise Bochner integral, real part of the trace; reason: Lean encoding
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 7.1, p. 66

import Mathlib
import Definitions.hex_8c.hex_4f.Def_ChanTomoPT_matrixNorms

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 7.1** (arXiv:2604.17369v2, Lemma 7.1, p. 66). Let `G` be a compact group acting on a
finite-dimensional Hilbert space `H ≅ ℂ^m` by `ρ`, and `X ∈ L(H)` positive semidefinite. Then
`tr((E_{g∼G}[ρ(g) X ρ(g)⁻¹])⁻¹ X) ≤ dim(H)`, where `E_{g∼G}` is the expectation over the Haar
measure of `G` and `(·)⁻¹` is the pseudo-inverse.

`G` is any compact topological group (a compact Lie group is one) with a Haar probability measure
`μ`; the action is a continuous unitary representation `ρ` (so `ρ(g)⁻¹ = ρ(g)†`). The expectation
of a matrix is entrywise; the trace is real, its real part is compared. -/
theorem lemma_7_1 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {m : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin m) ℂ)
    (hρ : Continuous fun g => ((ρ g : Matrix.unitaryGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))
    (X : Matrix (Fin m) (Fin m) ℂ) (hX : X.PosSemidef) :
    (Matrix.trace (herPinv (Matrix.of fun i j => ∫ g, (((ρ g : Matrix.unitaryGroup (Fin m) ℂ) :
        Matrix (Fin m) (Fin m) ℂ) * X * star ((ρ g : Matrix.unitaryGroup (Fin m) ℂ) :
          Matrix (Fin m) (Fin m) ℂ)) i j ∂μ) * X)).re ≤ m := by sorry

end ChanTomoPT
