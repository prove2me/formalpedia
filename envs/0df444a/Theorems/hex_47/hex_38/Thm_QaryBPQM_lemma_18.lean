-- Prove2me | Theorems.hex_47.hex_38.Thm_QaryBPQM_lemma_18
-- name    : QaryBPQM.lemma_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:19.273542+00:00
-- url     : https://prove2.me/theorems/473886b6-69ff-50d3-8a1f-400756b1fc28
-- title:
--   Lemma 18 — squared overlaps and the squared eigen list
-- statement:
--   Let $q\ge2$ and let $\{|\psi_u\rangle\}_{u\in[q]}$ be the outputs of a symmetric $q$-ary PSC with eigen list $\lambda$. Then
--   $$\sum_{u,u'\in[q]}|\langle\psi_u|\psi_{u'}\rangle|^2=\sum_{u\in[q]}\lambda_u^2 .$$
--
--   This trace identity ($\operatorname{Tr}G^2$ computed in two ways) is the starting point of the $\chi^2$ estimates of Lemma 20.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: "with Gram matrix G and eigen list λ" → a real list λ : ZMod q → ℝ with HasEigenList ψ λ (λ_m = Σ_j g_j ω^{jm} for every m); reason: the eigen list of a Gram matrix is real, so every symmetric PSC has exactly one such λ; the hypothesis names it and excludes nothing
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 18 (Appendix B-B, PDF p. 7)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 18 (Appendix B-B, PDF p. 7): for a symmetric q-ary PSC with eigen list
`λ`, `Σ_{u,u' ∈ [q]} |⟨ψ_u|ψ_{u'}⟩|² = Σ_{u ∈ [q]} λ_u²`. -/
theorem lemma_18 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι : Type} [Fintype ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) :
    ∑ u : ZMod q, ∑ u' : ZMod q, ‖⟪ψ u, ψ u'⟫_ℂ‖ ^ 2 = ∑ u : ZMod q, lam u ^ 2 := by sorry

end QaryBPQM
