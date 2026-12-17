-- Prove2me | Theorems.hex_29.hex_22.Thm_QIPCPQMA_lemma_2_12
-- name    : QIPCPQMA.lemma_2_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:35.160559+00:00
-- url     : https://prove2.me/theorems/2922c350-1934-55ad-a748-ce75d773754b
-- title:
--   Lemma 2.12 — stabilizer decomposition over canonical error representatives
-- statement:
--   Let $C=\mathrm{CSS}(H_X,H_Z)$ be a stabilizer code on $M$ qubits and let $\mathcal S$ contain, for each syndrome pair $(H_Xb,H_Za)$, the pair $(a,b)$ of minimum weight $|a\vee b|$ that is lexicographically smallest among the pairs with the same syndromes. Then every $M$-qubit state $|\psi\rangle$ decomposes as
--
--   $$|\psi\rangle=\sum_{(a,b)\in\mathcal S}\alpha_{a,b}\,X(a)Z(b)|\eta_{a,b}\rangle,$$
--
--   where each $|\eta_{a,b}\rangle\in C$ is a unit vector, the terms $X(a)Z(b)|\eta_{a,b}\rangle$ are pairwise orthogonal, and $\sum_{a,b}|\alpha_{a,b}|^2=1$.
--
--   The decomposition writes a corrupted codeword as a superposition of codewords hit by canonical Pauli errors; Lemmas 6.2-6.8 are stated in its terms.
--
--   Differences from the source:
--   - reading: the printed (garbled) definition of 𝒮 → one canonical representative per syndrome pair: minimum |a ∨ b|, then lexicographically smallest, comparing a first and then b, first coordinate most significant; reason: the proof assigns one pair (a, b) to each joint eigenspace with syndromes (r, s); this is the reading that makes the statement well formed
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 13, PDF 16, Lemma 2.12

import Definitions.hex_ac.hex_95.Def_QIPCPQMA_CSS

namespace QIPCPQMA

open Matrix

/-- arXiv:2606.09588v1, Lemma 2.12 (stabilizer decomposition, p. 13, PDF 16). Let
`C = CSS(H_X, H_Z)` be a stabilizer code on `M` qubits and `𝒮` the set of canonical error
representatives. Every `M`-qubit state `ψ` decomposes as
`ψ = ∑_{(a,b)∈𝒮} α_{a,b} X(a)Z(b) |η_{a,b}⟩` with unit vectors `|η_{a,b}⟩ ∈ C`, pairwise
orthogonal terms `X(a)Z(b)|η_{a,b}⟩`, and `∑ |α_{a,b}|² = 1`. -/
theorem lemma_2_12 {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (hcss : IsCSS HX HZ) (ψ : QVec M)
    (hψ : nsq ψ = 1) :
    ∃ (α : F2Vec M × F2Vec M → ℂ) (η : F2Vec M × F2Vec M → QVec M),
      (∀ ab ∈ repSet HX HZ, InCode HX HZ (η ab) ∧ nsq (η ab) = 1) ∧
      (∀ ab ∈ repSet HX HZ, ∀ ab' ∈ repSet HX HZ, ab ≠ ab' →
        qinner ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab)
          ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ η ab') = 0) ∧
      ∑ ab ∈ repSet HX HZ, ‖α ab‖ ^ 2 = 1 ∧
      ψ = ∑ ab ∈ repSet HX HZ, α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) := by sorry

end QIPCPQMA
