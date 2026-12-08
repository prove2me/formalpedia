-- Prove2me | Theorems.hex_0c.hex_2e.Thm_QaryBPQM_lemma_19
-- name    : QaryBPQM.lemma_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:22.417537+00:00
-- url     : https://prove2.me/theorems/0c2e7ac7-4638-5c26-9e93-51da08ff31e4
-- title:
--   Lemma 19 — first row of the Gram matrix from the eigen list
-- statement:
--   Let $q\ge2$ and let $G$ be a $q\times q$ matrix indexed by $\mathbb Z_q$ with first row $g=G_{0,:}$ and eigen list $\lambda_j=\sum_k g_k\,\omega^{kj}$. Then for every $i\in[q]$
--   $$g_i=\frac1q\sum_{j\in[q]}\lambda_j\,\omega^{-ij}.$$
--
--   This inverse Fourier relation lets the overlaps $\langle\psi_0|\psi_i\rangle$ be read off the eigen list; it is used in Lemmas 7, 13, 16 and 22.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - generalization: G a Gram matrix with eigen list λ → G any complex q×q matrix, λ its (complex) eigen list Σ_k g_k ω^{kj}; reason: the identity is Fourier inversion of the first row and the proof uses nothing else; for a Gram matrix the list is the paper's eigen list
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 19 (Appendix B-D, PDF p. 8)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 19 (Appendix B-D, PDF p. 8): the first row of a matrix `G` is recovered
from its eigen list `λ_j = Σ_k g_k ω^{kj}` by `g_i = (1/q) Σ_{j ∈ [q]} λ_j ω^{−ij}`. Stated for every
complex `q × q` matrix (the paper states it for Gram matrices). -/
theorem lemma_19 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (G : Matrix (ZMod q) (ZMod q) ℂ) (i : ZMod q) :
    G 0 i = (1 / (q : ℂ)) * ∑ j : ZMod q, eigenList G j * rou q (-(i * j)) := by sorry

end QaryBPQM
