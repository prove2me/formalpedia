-- Prove2me | Theorems.hex_1a.hex_50.Thm_StreamDQI_lemma_5_5
-- name    : StreamDQI.lemma_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:59.933724+00:00
-- url     : https://prove2.me/theorems/1a5050da-ebcf-5ea2-b1b6-ac7d7df27606
-- title:
--   Lemma 5.5 (p. 24): isolation test and augmented-syndrome decoding in O(qℓ log q) space and q^{O(qℓ)} time
-- statement:
--   For every $R\subseteq[n]$ (and $d=\lfloor\tau n\rfloor$, $\tau\in(0,1/2)$), the projection $\Pi_R$ and, on success, the map $|e\rangle\mapsto|H_Re\rangle$ can be implemented with $O(q\ell\log q)$ space and $q^{O(q\ell)}$ time with arbitrary one- and two-qubit gates: there is an absolute $C$ such that for every prime $q\ge3$, $\ell\ge1$, $\tau$ and $R$ there are at most $Cq\ell\log_2q$ qubits (an error register, a flag qubit and an augmented-syndrome register in binary; all other qubits start and end in $|0\rangle$) and two unitary circuits of at most $q^{Cq\ell}$ gates, one mapping $|e\rangle|0\rangle|0\rangle\mapsto|e\rangle|1[e\in G_R]\rangle|0\rangle$ for every $e$, the other mapping $|e\rangle|0\rangle|0\rangle\mapsto|0\rangle|0\rangle|H_Re\rangle$ for every $e\in G_R$.
--
--   Differences from the source:
--   - encoding: implement the projection Π_R → a unitary circuit computing the flag 1[e ∈ G_R] into a fresh qubit on every basis input (measuring the flag implements {Π_R, I − Π_R} by linearity); reason: this is the paper's implementation (p. 24: "Compute this flag reversibly, uncompute the work registers, and measure the flag")
--   - encoding: the map |e⟩ → |H_R e⟩ on success → a unitary circuit with |e⟩|0⟩ ↦ |0⟩|H_R e⟩ exactly for every e ∈ G_R; reason: the isometry on span{|e⟩ : e ∈ G_R} with the error register erased (p. 24)
-- source:
--   arXiv:2610.01902v2, Lemma 5.5, p. 24

import Mathlib
import Definitions.hex_04.hex_46.Def_StreamDQI_Circuits

set_option autoImplicit false

namespace StreamDQI

/-- **Lemma 5.5** (arXiv:2610.01902v2, p. 24). For every `R ⊆ [n]`, the projection `Π_R` and, on
success, the map `|e⟩ ↦ |H_R e⟩` can be implemented with `O(q ℓ log q)` space and `q^{O(qℓ)}`
time, in the gate model of arbitrary one- and two-qubit unitaries. There is an absolute `C` such
that for every prime `q ≥ 3`, `ℓ ≥ 1`, `τ ∈ (0, 1/2)` (`d = ⌊τ n⌋`) and `R`, there are at most
`C q ℓ log₂ q` qubits with an error register, a flag qubit and an augmented-syndrome register
(binary, positions `pos`; every other qubit is a work qubit starting and ending in `|0⟩`) and two
unitary circuits of at most `q^{C q ℓ}` gates: `Cflag` maps `|e⟩|0⟩|0⟩ ↦ |e⟩|1[e ∈ G_R]⟩|0⟩` for
every `e ∈ Σ^n` (so measuring the flag implements `{Π_R, I − Π_R}`), and `Cdec` maps
`|e⟩|0⟩|0⟩ ↦ |0⟩|0⟩|H_R e⟩` for every `e ∈ G_R`. -/
theorem lemma_5_5 : ∃ C : ℝ, 0 < C ∧ ∀ (q ℓ : ℕ) [Fact q.Prime], 3 ≤ q → 1 ≤ ℓ →
    ∀ τ : ℝ, 0 < τ → τ < 1 / 2 → ∀ R : Finset (Fin (q - 1)),
      ∃ (m : ℕ) (pos : Lemma55Reg q ℓ R ↪ Fin m) (Cflag Cdec : List (QInstr m)),
        (m : ℝ) ≤ C * q * ℓ * Real.logb 2 q ∧
        (∀ g ∈ Cflag, g.IsUnitary) ∧ (∀ g ∈ Cdec, g.IsUnitary) ∧
        (Cflag.length : ℝ) ≤ (q : ℝ) ^ (C * q * ℓ) ∧
        (Cdec.length : ℝ) ≤ (q : ℝ) ^ (C * q * ℓ) ∧
        (∀ e : Fin (q - 1) → Sym q ℓ,
          runVec Cflag (ket (basisOf pos (lemma55Bits e false 0 0))) =
            ket (basisOf pos (lemma55Bits e (decide (e ∈ isoSet τ R)) 0 0))) ∧
        (∀ e ∈ isoSet τ R,
          runVec Cdec (ket (basisOf pos (lemma55Bits e false 0 0))) =
            ket (basisOf pos (lemma55Bits 0 false (augSyn R e).1 (augSyn R e).2))) := by sorry

end StreamDQI
