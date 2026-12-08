-- Prove2me | Theorems.hex_1c.hex_fa.Thm_QCTradeoff_theorem_7_3
-- name    : QCTradeoff.theorem_7_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:42.42669+00:00
-- url     : https://prove2.me/theorems/1cfa9da0-9aae-5f1e-9a5e-65becefc664d
-- title:
--   Theorem 7.3 — blind compression with free classical storage iff $Q\ge\sum_la_lS(E_l)=S(E)-H(a)$ (corrected: the positive-weight part of each block is irreducible)
-- statement:
--   Let $E=\bigcup_{l=1}^La_lE_l$ be a decomposition of the valid ensemble $E$ into orthogonal, irreducible subensembles such that, in every block, the labels of positive weight still form an irreducible family (in particular, any ensemble with all $p_i>0$). Then
--   1. blind compression of $E$ to $Q$ qubits per signal plus auxiliary classical storage is possible if and only if $Q\ge\sum_la_lS(E_l)$;
--   2. $\sum_la_lS(E_l)=S(E)-H(a_1,\dots,a_L)$ (Eq. (119)).
--
--   Differences from the source:
--   - correction: decomposition of E (weights not required positive) → hypothesis: in every block the labels with p_i > 0 form an irreducible family (every ensemble with all p_i > 0 satisfies it); reason: same root cause as Proposition 7.2, on which the converse rests (its proof assumes all p_i > 0, p. 47): a zero-weight state non-orthogonal to two orthogonal states glues them into one irreducible block. Counterexample: E = {|0⟩ (1/2), |1⟩ (1/2), |+⟩ (0)} is one irreducible block with Σ a_l S(E_l) = S(E) = 1, but measuring {|0⟩, |1⟩} and storing the result classically compresses blindly with Q = 0. The claim fails exactly when the positive-weight part of some block is reducible (then Σ a_l S(E_l) exceeds the value for the decomposition of the support by a positive mixing entropy, and every Q in between is achievable); when every positive-weight part is irreducible, zero-weight labels change neither a_l, S(E_l) nor the fidelity, and the printed claim holds and is kept
--   - reading: "blind compression … plus auxiliary classical storage" (notion of [4]) → Definition 2.4-style asymptotic condition with a CPTP encoder whose output on every signal is classical on C (Eq. (9)), no bound on dim C, (1/n) log₂ d_B ≤ Q + δ; reason: the paper uses the notion of [4] without restating it; this is Definition 2.1 with Eq. (9) and free C
--   - encoding: labels L of the blocks, a_l, S(E_l) → a finite type Λ with blk : ι → Λ; a_l = Σ_{blk i = l} p_i; S(E_l) the entropy of Σ (p_i/a_l) ϕ_i; reason: same quantities; an empty block has a_l = 0 and contributes 0
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Theorem 7.3, p. 33

import Mathlib
import Definitions.hex_a1.hex_6d.Def_QCTradeoff_Blind

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Theorem 7.3** (arXiv:quant-ph/0204038v1, p. 33; corrected: the positive-weight part of each block is
irreducible). Let `E = ⋃_l a_l E_l` be a decomposition of the valid ensemble `E` into orthogonal
irreducible subensembles such that the labels of positive weight in each block still form an
irreducible family (in particular, every ensemble with all `p_i > 0`). Then blind compression of `E` to `Q` qubits per signal plus auxiliary
classical storage is possible if and only if `Q ≥ ∑_l a_l S(E_l)`, and
`∑_l a_l S(E_l) = S(E) − H(a_1, …, a_L)` (Eq. (119)). -/
theorem theorem_7_3 {ι H Λ : Type} [Fintype ι] [Fintype H] [DecidableEq H] [Fintype Λ]
    [DecidableEq Λ] (E : Ensemble ι H) (hE : E.IsValid) (blk : ι → Λ)
    (hdec : IsOrthIrredDecomp E.ψ blk)
    (hsupp : ∀ l, IsIrreducibleOn E.ψ {i | blk i = l ∧ 0 < E.p i}) :
    (∀ Q : ℝ, BlindCanCompress E Q ↔
      ∑ l, blockWeight E.p blk l * blockEntropy E blk l ≤ Q) ∧
    ∑ l, blockWeight E.p blk l * blockEntropy E blk l =
      E.entropy - BBPSSW.Distill.shannonBits (blockWeight E.p blk) := by sorry

end QCTradeoff
