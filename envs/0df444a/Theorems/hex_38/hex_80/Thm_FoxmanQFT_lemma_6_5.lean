-- Prove2me | Theorems.hex_38.hex_80.Thm_FoxmanQFT_lemma_6_5
-- name    : FoxmanQFT.lemma_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:45.647554+00:00
-- url     : https://prove2.me/theorems/3880077e-cc55-587d-8008-43ded3da2452
-- title:
--   Lemma 6.5 — an efficient isometric approximation of $\mathcal E$
-- statement:
--   There are absolute constants $C,k$ such that for $A\in\{P_n(d),P_{n-1/2}(d),B_n(d),B_{r,s}(d)\}$ (paper's basis) with next smaller member $C$ of its chain, $\delta=d^{-1/2}|A|\le1/2$ and $0<\varepsilon\le1$, there is an isometric operator $\tilde{\mathcal E}$ from the Fourier register of $C$ to that of $A$, implementable to operator norm error $\varepsilon$ with gate complexity
--   $$\tilde O\big(\sqrt n\,(n^2\log d+\log(1/\varepsilon))\big),\qquad\text{(6.34)}$$
--   such that
--   $$\|\tilde{\mathcal E}-\mathcal E\|_\infty\le C\,n^{1/4}(\delta+\varepsilon).\qquad\text{(6.35)}$$
--
--   Differences from the source:
--   - reading: quantum circuits, gate complexity, `implemented to operator norm error` (no model fixed, p. 14, p. 36) → circuits of arbitrary one- and two-qubit unitary gates; gate complexity = number of gates; |σ,P,Q⟩ stored by the bit strings of P and Q, all other qubits |0⟩ before and after; `implemented to error η` = ‖U J_in − J_out X‖_∞ ≤ η; reason: the cost model of the captain brief; arbitrary two-qubit gates make the log(1/ε) dependence meaningful
--   - reading: Õ(f), hiding polylog(n), poly log log d, poly log log(1/ε) (p. 36) → C·f·log(2+f)^k with absolute C, k quantified before every parameter; reason: explicit form of the paper's soft-O; log(2+f)^k dominates the hidden factors
--   - reading: δ = d^{−1/2}|A| with d ≫ poly(|A|) (pp. 29, 68) → hypothesis d^{−1/2}|A| ≤ 1/2; reason: the regime the proofs need (Lemma A.4 needs ε < 1); the paper's O-bounds are asymptotic in it
--   - reading: O(n^{1/4}(δ+ε)) → C n^{1/4}(δ+ε); reason: absolute C
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
--   - encoding: P_{n−1/2}(d) with the propagating number omitting the block of n, n′ (p. 23) → level 2n − 1 of the chain (5.23) inside n columns (= halfSet n) and pnHalf D = pn D − 1; reason: the block of n, n′ is always propagating
--   - encoding: B_{r,s}(d), n = r + s → r ≤ s; reason: the paper's own WLOG for the chain (5.24), p. 35
--   - generalization: B_{r,s}(d) in the paper's orthogonal form along (5.24), with the matrix entries (D.12)–(D.15) → every orthogonal-form adapted basis along (5.24) with the labels of Thm 4.15 (`IsWalledOrthoBasis`), no sign condition; reason: the statement does not depend on the phase of a path vector, and the paper's walled basis, whatever its phases, is one such basis (Appendix D.2, p. 60, does not fix the phases along (5.24))
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 6.5, p. 43

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

namespace FoxmanQFT

open SemisimpleQFT

/-- Lemma 6.5 (arXiv:2605.05337v2, p. 43). There are absolute constants `C, k` such that for
`A ∈ {P_n(d), P_{n-1/2}(d), B_n(d), B_{r,s}(d)}` (paper's basis, `d` in the semisimple range,
`n = r + s` for `B_{r,s}`) with the next smaller member `C` of its chain (Section 5.3), in the regime
`δ = d^{-1/2} |A| ≤ 1/2`, and every `0 < ε ≤ 1`: there is an isometric operator `Ẽ` from the Fourier
register of `C` to that of `A` which is implemented to operator norm error `ε` by a circuit of
one- and two-qubit gates with gate complexity `Õ(√n (n² log d + log(1/ε)))` (6.34), and
`‖Ẽ - E‖_∞ ≤ C n^{1/4} (δ + ε)` (6.35), `E = E(A, C)` the embedding map of Definition 6.3.
`Õ(f)` is `C f log(2 + f)^k`. -/
theorem lemma_6_5 :
    ∃ (C : ℝ) (k : ℕ),
      (∀ (n d : ℕ) (ε : ℝ), 1 ≤ n → 2 * n < d + 2 → 0 < ε → ε ≤ 1 →
        (Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), IsPaperBasisPartition G →
        ∃ Et : Matrix (G.F (2 * n) le_rfl).Idx (G.F (2 * n - 1) (Nat.sub_le (2 * n) 1)).Idx ℂ,
          Et.conjTranspose * Et = 1 ∧
          (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
            (c.size : ℝ) ≤ softO C k (Real.sqrt (n : ℝ) *
              ((n : ℝ) ^ 2 * Real.log d + Real.log (1 / ε))) ∧
            Implements w c (fourierBits shapeBits (G.F (2 * n - 1) (Nat.sub_le (2 * n) 1)))
              (fourierBits shapeBits (G.F (2 * n) le_rfl)) Et ε) ∧
          QAlgorithms.specNorm (Et - embedE G (2 * n - 1) (2 * n) (Nat.sub_le (2 * n) 1) le_rfl) ≤
            C * (n : ℝ) ^ ((1 : ℝ) / 4) * ((Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d + ε)) ∧
      (∀ (n d : ℕ) (ε : ℝ), 1 ≤ n → 2 * n < d + 2 → 0 < ε → ε ≤ 1 →
        (Nat.card (partitionLevel n (2 * n - 1)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (2 * n - 1) (partitionLevel n) d (partitionBratteli n), IsPaperBasisPartition G →
        ∃ Et : Matrix (G.F (2 * n - 1) le_rfl).Idx (G.F (2 * n - 2) (Nat.sub_le_sub_left (Nat.le_succ 1) (2 * n))).Idx ℂ,
          Et.conjTranspose * Et = 1 ∧
          (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
            (c.size : ℝ) ≤ softO C k (Real.sqrt (n : ℝ) *
              ((n : ℝ) ^ 2 * Real.log d + Real.log (1 / ε))) ∧
            Implements w c (fourierBits shapeBits (G.F (2 * n - 2) (Nat.sub_le_sub_left (Nat.le_succ 1) (2 * n))))
              (fourierBits shapeBits (G.F (2 * n - 1) le_rfl)) Et ε) ∧
          QAlgorithms.specNorm (Et - embedE G (2 * n - 2) (2 * n - 1) (Nat.sub_le_sub_left (Nat.le_succ 1) (2 * n)) le_rfl) ≤
            C * (n : ℝ) ^ ((1 : ℝ) / 4) * ((Nat.card (partitionLevel n (2 * n - 1)) : ℝ) / Real.sqrt d + ε)) ∧
      (∀ (n d : ℕ) (ε : ℝ), 1 ≤ n → n < d → 0 < ε → ε ≤ 1 →
        (Nat.card (brauerLevel n (n)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (n) (brauerLevel n) d (brauerBratteli n), IsPaperBasisBrauer G →
        ∃ Et : Matrix (G.F (n) le_rfl).Idx (G.F (n - 1) (Nat.sub_le n 1)).Idx ℂ,
          Et.conjTranspose * Et = 1 ∧
          (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
            (c.size : ℝ) ≤ softO C k (Real.sqrt (n : ℝ) *
              ((n : ℝ) ^ 2 * Real.log d + Real.log (1 / ε))) ∧
            Implements w c (fourierBits shapeBits (G.F (n - 1) (Nat.sub_le n 1)))
              (fourierBits shapeBits (G.F (n) le_rfl)) Et ε) ∧
          QAlgorithms.specNorm (Et - embedE G (n - 1) (n) (Nat.sub_le n 1) le_rfl) ≤
            C * (n : ℝ) ^ ((1 : ℝ) / 4) * ((Nat.card (brauerLevel n (n)) : ℝ) / Real.sqrt d + ε)) ∧
      (∀ (r s d : ℕ) (ε : ℝ), r ≤ s → 1 ≤ r + s → r + s < d + 2 → 0 < ε → ε ≤ 1 →
        (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)), IsWalledOrthoBasis G →
        ∃ Et : Matrix (G.F (r + s) le_rfl).Idx (G.F (r + s - 1) (Nat.sub_le (r + s) 1)).Idx ℂ,
          Et.conjTranspose * Et = 1 ∧
          (∃ (w : ℕ) (c : QAlgorithms.Circuit localGates w),
            (c.size : ℝ) ≤ softO C k (Real.sqrt ((r + s : ℕ) : ℝ) *
              (((r + s : ℕ) : ℝ) ^ 2 * Real.log d + Real.log (1 / ε))) ∧
            Implements w c (fourierBits pairBits (G.F (r + s - 1) (Nat.sub_le (r + s) 1)))
              (fourierBits pairBits (G.F (r + s) le_rfl)) Et ε) ∧
          QAlgorithms.specNorm (Et - embedE G (r + s - 1) (r + s) (Nat.sub_le (r + s) 1) le_rfl) ≤
            C * ((r + s : ℕ) : ℝ) ^ ((1 : ℝ) / 4) * ((Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d + ε)) := by sorry

end FoxmanQFT
