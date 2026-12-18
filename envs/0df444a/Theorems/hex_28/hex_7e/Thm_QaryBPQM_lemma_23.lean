-- Prove2me | Theorems.hex_28.hex_7e.Thm_QaryBPQM_lemma_23
-- name    : QaryBPQM.lemma_23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:46.527476+00:00
-- url     : https://prove2.me/theorems/287e0524-97d6-5312-9eef-4276a2bcd02f
-- title:
--   Lemma 23 — Holevo information of the bit-node combination
-- statement:
--   Let $q\ge2$ and let $W_1,W_2$ be symmetric $q$-ary PSCs with eigen lists $\lambda^{(1)},\lambda^{(2)}$ and normalized eigen lists $\mu^{(i)}_j=\lambda^{(i)}_j/q$. Then
--   $$I(W_1\circledast W_2)=H\big(\mu^{(1)}*\mu^{(2)}\big),$$
--   where $*$ is the cyclic convolution on $\mathbb Z_q$ and $H$ the Shannon entropy.
--
--   The bit-node Holevo information is thus an explicit function of the two input eigen lists.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: "with Gram matrix G and eigen list λ" → a real list λ : ZMod q → ℝ with HasEigenList ψ λ (λ_m = Σ_j g_j ω^{jm} for every m); reason: the eigen list of a Gram matrix is real, so every symmetric PSC has exactly one such λ; the hypothesis names it and excludes nothing
--   - reading: preamble "for the check node and bit node combined channels W1 ⊞ W2 and W1 ⊛ W2, the following relations hold" → only the bit-node identity; reason: the lemma states a relation for W1 ⊛ W2 only; nothing is asserted about W1 ⊞ W2
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 23 (Appendix F-C, PDF p. 18)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 23 (Appendix F-C, PDF p. 18): for symmetric q-ary PSCs `W₁, W₂` with
eigen lists `λ₁, λ₂`, `I(W₁ ⊛ W₂) = H(μ^{(1)} ∗ μ^{(2)})` with `μ^{(i)}_j = λ^{(i)}_j/q` and `∗` the
cyclic convolution on `ℤ_q`. -/
theorem lemma_23 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)
    (lam₁ lam₂ : ZMod q → ℝ) (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂)
    (hlam₁ : HasEigenList ψ₁ lam₁) (hlam₂ : HasEigenList ψ₂ lam₂) :
    holevo (bitComb (pureChan ψ₁) (pureChan ψ₂)) =
      shannon (cconv (normEigen lam₁) (normEigen lam₂)) := by sorry

end QaryBPQM
