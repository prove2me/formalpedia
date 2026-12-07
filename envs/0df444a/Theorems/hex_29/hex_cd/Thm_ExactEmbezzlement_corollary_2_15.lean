-- Prove2me | Theorems.hex_29.hex_cd.Thm_ExactEmbezzlement_corollary_2_15
-- name    : ExactEmbezzlement.corollary_2_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:01.872639+00:00
-- url     : https://prove2.me/theorems/29cdad6e-82f0-5968-a64b-7882d7116ef5
-- title:
--   Corollary 2.15 — contractions can be replaced by unitaries
-- statement:
--   Let $\psi$ be a unit vector.
--
--   1. If $(R,\psi)$ exactly embezzles $\varphi$ in $(M,H)$, there are a unitary $U\in M_d\otimes M$ and a unit vector $\zeta$ such that $(U,\zeta)$ exactly embezzles $\varphi$ in $(M,H)$.
--   2. If $(R,T,\psi)$ exactly embezzles $\varphi$ in $(M,M',H)$, there are unitaries $U\in M_d\otimes M$, $V\in M'\otimes M_d$ and a unit vector $\eta$ such that $(U,V,\eta)$ exactly embezzles $\varphi$ in $(M,M',H)$.
--
--   Differences from the source: none.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Corollary 2.15, p. 16 (PDF page 16)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Corollary 2.15 (arXiv:2605.22713v2, p. 16): contractions can be replaced by unitaries in the
same algebras (at the cost of changing the catalyst vector). -/
theorem corollary_2_15 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (ψ : H) (hψ : ‖ψ‖ = 1) :
    (∀ R : BlockMat d H, IsMonopartite M φ R ψ →
      ∃ U : BlockMat d H, (∀ i j, U i j ∈ M) ∧ IsUnitaryBlock U ∧
        ∃ ζ : H, ‖ζ‖ = 1 ∧ IsMonopartite M φ U ζ) ∧
    (∀ R T : BlockMat d H, IsBipartite M φ R T ψ →
      ∃ U V : BlockMat d H, (∀ i j, U i j ∈ M) ∧ (∀ i j, V i j ∈ M.commutant) ∧
        IsUnitaryBlock U ∧ IsUnitaryBlock V ∧ ∃ η : H, ‖η‖ = 1 ∧ IsBipartite M φ U V η) := by sorry

end ExactEmbezzlement
