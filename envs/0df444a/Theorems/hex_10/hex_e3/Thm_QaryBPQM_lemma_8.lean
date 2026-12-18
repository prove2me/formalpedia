-- Prove2me | Theorems.hex_10.hex_e3.Thm_QaryBPQM_lemma_8
-- name    : QaryBPQM.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:54.461489+00:00
-- url     : https://prove2.me/theorems/10e39cde-8a91-5ee3-92cc-24db5e0d9be5
-- title:
--   Lemma 8 — Holevo information and channel fidelity from the Gram matrix
-- statement:
--   Let $q\ge2$ and let $W:u\mapsto|\psi_u\rangle\langle\psi_u|$ be a symmetric $q$-ary PSC with circulant Gram matrix $G$, first row $g$ and eigen list $\lambda$. For the uniform input distribution,
--   $$I(W)=H(\mu),\qquad F(W)=\frac1{q-1}\sum_{u=1}^{q-1}|g_u| ,$$
--   where $\mu_j=\lambda_j/q$ is the normalized eigen list, $H$ is the Shannon entropy, $I$ is the symmetric Holevo information and $F$ is the channel fidelity (both the general definitions of Appendix C).
--
--   Both information measures of a symmetric PSC are therefore functions of its eigen list alone.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: "with Gram matrix G and eigen list λ" → a real list λ : ZMod q → ℝ with HasEigenList ψ λ (λ_m = Σ_j g_j ω^{jm} for every m); reason: the eigen list of a Gram matrix is real, so every symmetric PSC has exactly one such λ; the hypothesis names it and excludes nothing
--   - encoding: Σ_{u=1}^{q−1} |g_u| → sum over u ∈ ZMod q with u ≠ 0 of ‖G_{0,u}‖; reason: the same index set in ℤ_q
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 8 (PDF p. 2; proof Appendix C-A, PDF p. 9)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 8 (PDF p. 2; proof Appendix C-A, PDF p. 9): for a symmetric q-ary PSC
`W : u ↦ |ψ_u⟩⟨ψ_u|` with eigen list `λ` and uniform input, `I(W) = H(μ)` with `μ_j = λ_j/q`, and
`F(W) = (1/(q−1)) Σ_{u=1}^{q−1} |g_u|` with `g = G_{0,:}` the first row of the Gram matrix. -/
theorem lemma_8 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (lam : ZMod q → ℝ)
    (hψ : IsSymPSC ψ) (hlam : HasEigenList ψ lam) :
    holevo (pureChan ψ) = shannon (normEigen lam) ∧
    chanFid (pureChan ψ) =
      (1 / ((q : ℝ) - 1)) * ∑ u ∈ (Finset.univ.erase (0 : ZMod q)), ‖gram ψ 0 u‖ := by sorry

end QaryBPQM
