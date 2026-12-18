-- Prove2me | Theorems.hex_47.hex_86.Thm_QaryBPQM_heralded_holevo
-- name    : QaryBPQM.heralded_holevo
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:54.169679+00:00
-- url     : https://prove2.me/theorems/47869c6f-8424-550f-b877-0f393d4ad21f
-- title:
--   Appendix G — Holevo information of a heralded mixture is the average information
-- statement:
--   Let $q\ge2$ and let $W_H(j)=\sum_{x\in X}p_x\,W_x(j)\otimes|x\rangle\langle x|$ be a heralded mixture of symmetric $q$-ary PSCs $W_x$ over a finite alphabet $X$ with probability distribution $p$. Then
--   $$I(W_H)=\sum_{x\in X}p_x\,I(W_x)=\mathbb E_x\big[I(W_x)\big].$$
--
--   Here $I(W_H)$ is the symmetric Holevo information of the mixed outputs $W_H(j)$. The identity is used for Lemma 26.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: Definition 24: components W_x on the output space of W_H → all components ψ^x share one finite output space ℂ^κ; herald register ℂ^X with its standard basis; reason: the sum Σ_x p_x W_x(j) ⊗ |x⟩⟨x| in Definition 24 requires a common space; any orthonormal herald basis is unitarily equivalent to the standard one
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Appendix G, displayed identity (PDF p. 19)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Appendix G, displayed identity (PDF p. 19): the symmetric Holevo information of
a heralded mixture `W_H(j) = Σ_x p_x W_x(j) ⊗ |x⟩⟨x|` of symmetric q-ary PSCs is the average of the
component informations, `I(W_H) = Σ_{x ∈ X} p_x I(W_x)`. -/
theorem heralded_holevo {q : ℕ} [NeZero q] (hq : 2 ≤ q) {κ X : Type} [Fintype κ] [DecidableEq κ]
    [Fintype X] [DecidableEq X] (p : X → ℝ) (ψ : X → ZMod q → EuclideanSpace ℂ κ)
    (hH : IsHeraldedSymMix p ψ) :
    holevo (heraldOut p ψ) = ∑ x : X, p x * holevo (pureChan (ψ x)) := by sorry

end QaryBPQM
