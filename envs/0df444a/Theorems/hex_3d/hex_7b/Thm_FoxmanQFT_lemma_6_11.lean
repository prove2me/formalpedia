-- Prove2me | Theorems.hex_3d.hex_7b.Thm_FoxmanQFT_lemma_6_11
-- name    : FoxmanQFT.lemma_6_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:05.944479+00:00
-- url     : https://prove2.me/theorems/3d7bc384-0f58-5ce5-9d70-b5fc1b48f181
-- title:
--   Lemma 6.11 — correctness of the accumulate step (corrected: complete transversals for $B_n(d)$, $n$ even; adjoint hypothesis on the implementations)
-- statement:
--   Let $A\in\{B_n(d),B_{r,s}(d),P_n(d)\}$ be one of the three algebras. Let $B$ be its subalgebra in the chain (5.23)–(5.24): $B_{n-1}(d)$ or $B_{n-2}(d)$, $B_{r,s-1}(d)$ or $B_{r-1,r-1}(d)$, or $P_{n-1}(d)$. Let $W$ be the ordered transversals of Definition 6.2 (corrected for $B_n(d)$, $n$ even). Fourier transforms are taken in the paper's basis, $d$ lies in the semisimple range, $\delta=d^{-1/2}|A|\le1/2$ and $0<\varepsilon\le1$.
--
--   For every $C_0,k_0$ there are $C,k$ such that:
--
--   1. $W$ is a complete set of transversals: every $a\in D(A)$ is $w_1D_bw_2$ for some $(w_1,w_2)\in W$ and $D_b\in D(B)$.
--   2. Let every $a$ be factored by its last possible factorization (Definition 6.1). Let $|\psi_2\rangle$ be the state (6.30) of an input $|\psi_0\rangle=\sum_af(a)|a\rangle$. Consider any implementation of the iterations of Algorithm 1 whose embedding operators $\tilde U$ (Table 2) and controlled permutation gates are within $\eta=C_0|A|^{k_0}(\delta+\varepsilon)$ of the exact operators, in the sense of the definition file. Then Algorithm 1 maps $|\psi_2\rangle$ to
--   $$\sum_{a\in\mathcal B(A)}f(a)\,|\perp\rangle_L\otimes|\perp\rangle_R\otimes\widetilde{\mathrm{FT}}_A|D_a\rangle_S\qquad(6.67)$$
--   up to an error of $2$-norm at most $C|A|^k(\delta+\varepsilon)\|f\|_2$.
--
--   This is the correctness of the accumulate step. Together with the recursion of Step 2 it gives the error bound (6.78) of Theorem 6.12.
--
--   **Formalization Note** The controls of Lemmas 6.5 and 6.7–6.10 bound $\tilde U$ only on the span of the Fourier states they treat. Hypothesis 4 of the implementation bundle bounds the adjoint $\tilde U^\dagger$ on the rest; without it, a unitary extension could fire the control of line 12 at a later transversal.
--
--   Differences from the source:
--   - correction: Definition 6.2, Eq. (6.17), B_n(d) with n even: second half ((i n−1)(j n), (k n−1)(l n)) with i < j, k < l → i ≠ j (ordered top pair), k < l; reason: with i < j and k < l only the non-crossing pairs of lines through the columns n−1, n are factored; the swap s_1 ∈ B_2(d) has no factorization (DISPROOF.md), so W is not the complete set of transversals that Definition 6.1 and Lemma 6.11 require; letting the top pair be ordered factors every diagram with pn ≥ 2
--   - correction: the implementations Ũ of Table 2, controlled by Lemmas 6.5, 6.7–6.10 only on the span of F̃T_B|D_c⟩ for the diagrams of each lemma → added hypothesis 4 of IsIterImpl: Ũ† maps every Fourier state of A orthogonal to span{F̃T_A|r_1 D_c r_2⟩ : D_c in the controlled span} to a state with at most η weight on the Fourier states of B; reason: the proof (p. 50) needs T T† = I for later transversals, with T defined on all of D(B); the paper's F̃ (6.53), (6.60)–(6.63) are 0 off the ∅ sector, and an arbitrary unitary extension can make the control of line 12 fire for a later transversal (HARD.md); the hypothesis holds for Ẽ of Lemma 6.5 (completed to a unitary on S) and for the unitary that exchanges the ∅ sector of B with its F̃-image; excluded: extensions that send the Fourier states of B outside the target span
--   - reading: (i n−1)(j n), (k n−1)(l n), (i r)(j n) as products of transpositions → the permutation diagram joining i with n−1 and j with n (pairPerm), and on the bottom side its inverse joining n−1 with k and n with l; reason: the product order is not fixed by the paper (footnote 27: the order among permutations does not matter); this is the reading under which Cases Brauer 1, Walled Brauer 2, Partition 2–3 (p. 38) factor the diagrams they describe; equal to the printed product when j ∉ {i, n−1}
--   - reading: Algorithm 1 run with the approximate embeddings Ũ, Ũ† (Table 2) and controlled-ρ(π) gates implemented up to O(poly(|A|)(δ+ε)) → for every C₀, k₀ there are C, k: every family of unitaries Ũ, P̃_f, P̃_b satisfying IsIterImpl with η = C₀|A|^{k₀}(δ+ε); reason: the lemma's error is stated in terms of the errors of Lemmas 6.5–6.10; the implementations are quantified universally
--   - reading: transforms |ψ_2⟩ into (6.67) up to O(poly(|A|)(δ+ε)) error → ‖Alg ψ_2 − Σ_a f(a)|⊥⟩|⊥⟩F̃T_A|D_a⟩‖₂ ≤ C|A|^k(δ+ε)‖f‖₂ for every input f, C, k quantified before n, r, s, d, ε; reason: operator norm error on the input |ψ_0⟩ = Σ f(a)|a⟩ in the computational basis
--   - reading: W is a complete set of transversals (Definition 6.1, p. 40) → first conclusion clause: every a ∈ D(A) equals w_1 D_b w_2 for some (w_1, w_2) ∈ W and D_b ∈ D(B); reason: Definition 6.1 requires completeness and Algorithm 1 is only defined on factored inputs; stating it as a conclusion keeps the second clause from being vacuous
--   - generalization: the last possible factorization a = w_1 D_b w_2 chosen in Step 1 → every choice of D_b with a = w_1 D_b w_2 for the last possible (w_1, w_2); reason: covers the paper's choice; the factor D_b is unique for the transversals used, so it specializes to the paper's statement
--   - reading: O(poly(|A|)·x) → C·|A|^k·x with C, k quantified before n, r, s, d, ε; reason: explicit constants, uniform over the families as the paper's O(·) is
--   - reading: δ = d^{−1/2}|A| with d ≫ poly(|A|) (pp. 29, 68) → hypothesis d^{−1/2}|A| ≤ 1/2; reason: the regime the proofs need; the paper's O-bounds are asymptotic in it
--   - reading: the subalgebra adapted basis of Section 5.3 in the orthogonal form of Section 5.4, with the matrix entries of Appendix D → for B_n(d), P_n(d), P_{n−1/2}(d): every adapted (GTSystem) basis that is in the orthogonal form, carries the labels of Thms 4.12–4.15 (`…Pin`) and has the Appendix-D signs (`BrauerSign`, `PartitionSign`); reason: Section 5.4 fixes the path vectors only up to a phase per Bratteli edge; the sign predicates encode the nonnegative entries (D.2), (D.7), those of Lemma D.5 and the swap entries of (D.52) on two-box squares, and they fix every phase the Fourier transform sees (MODERATION_NOTES.md, Conventions 2)
--   - encoding: registers L and R holding words w'_1, w'_2 or the symbol ⊥ → one register Option (Fin |W|): none = |⊥⟩_L|⊥⟩_R, some j = the j-th transversal; reason: the two registers are only ever tested and exchanged together (lines 8, 13, 15)
--   - encoding: the S register holding a Fourier state of B or of A (Fig. 11) → the basis (Fourier indices of B) ⊕ (Fourier indices of A); the controlled-ρ(π) gates act as the identity on the B part; reason: Fig. 11 caption: the controlled-ρ(π) gates are only applied on the part with irreps of A
--   - encoding: w_1 D_b w_2, r_1 D_c r_2 and F̃T_A|r_1 D_c r_2⟩ → diagram composition comp, and F̃T of the scaled basis element of the product diagram; reason: no loops are closed in these products, so the algebra product is the diagram itself; the scale factors are those of (4.10), as in Lemmas 6.7–6.10
--   - encoding: B_n(d) with n ≥ 1, B_{r,s}(d) with B_{r,s−1} or B_{r−1,r−1} existing, P_n(d) with b_{n−1} defined → hypotheses 1 ≤ n (Brauer), 1 ≤ s (walled, r ≤ s), 2 ≤ n (partition); reason: excludes only the cases where B or the generator b_{n−1} of (6.20)–(6.26) is undefined
--   - encoding: the members of a chain on their own columns → all members inside n columns, missing columns being vertical strands; reason: an isomorphic copy; scales and Fourier norms agree
--   - generalization: B_{r,s}(d) in the paper's orthogonal form along (5.24), with the matrix entries (D.12)–(D.15) → every orthogonal-form adapted basis along (5.24) with the labels of Thm 4.15 (`IsWalledOrthoBasis`), no sign condition; reason: the statement does not depend on the phase of a path vector, and the paper's walled basis, whatever its phases, is one such basis (Appendix D.2, p. 60, does not fix the phases along (5.24))
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Lemma 6.11, p. 49

import Definitions.hex_18.hex_11.Def_FoxmanQFT_Algorithm1

namespace FoxmanQFT

open SemisimpleQFT Matrix

/-- Lemma 6.11 (arXiv:2605.05337v2, p. 49; corrected: complete transversals for `B_n(d)`, `n` even,
and a hypothesis on the implementations off the controlled span). For every `C₀, k₀` there are
`C, k` such that the following holds for `A ∈ {B_n(d), B_{r,s}(d), P_n(d)}` (paper's basis along
the chains (5.23)–(5.24); `d` in the semisimple range; regime `δ = d^{-1/2}|A| ≤ 1/2`; `0 < ε ≤ 1`),
the subalgebra `B` and the ordered transversals `W` of Definition 6.2:
1. `W` is a complete set of transversals: every diagram `a ∈ D(A)` is `w_1 D_b w_2` for some
   `(w_1, w_2) ∈ W` and `D_b ∈ D(B)`;
2. for every last possible factorization `a = w_1 D_b w_2` (Definition 6.1), every input
   `|ψ_0⟩ = Σ_a f(a)|a⟩`, and every implementation of the iterations of Algorithm 1 whose
   embedding operators `Ũ` (Table 2) and controlled permutation gates are within
   `η = C₀ |A|^{k₀} (δ + ε)` of the exact operators (`IsIterImpl`), Algorithm 1 transforms
   `|ψ_2⟩` (6.30) into `Σ_a f(a) |⊥⟩_L ⊗ |⊥⟩_R ⊗ F̃T_A|D_a⟩_S` (6.67) up to
   `C |A|^k (δ + ε) ‖f‖₂`. -/
theorem lemma_6_11 :
    ∀ (C₀ : ℝ) (k₀ : ℕ), ∃ (C : ℝ) (k : ℕ),
      (∀ (n d : ℕ) (ε : ℝ), 1 ≤ n → n < d → 0 < ε → ε ≤ 1 →
        (Nat.card (brauerLevel n n) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT n (brauerLevel n) d (brauerBratteli n), IsPaperBasisBrauer G →
        (∀ a : brauerLevel n n, ∃ (j : Fin (brauerW n).length) (Db : Diagram n),
          Db ∈ brauerLevel n (brauerSub n) ∧ ((brauerW n).get j).apply Db = a.1) ∧
        (∀ (widx : brauerLevel n n → Fin (brauerW n).length)
            (fb : brauerLevel n n → brauerLevel n (brauerSub n)),
          (∀ a, IsLastPossible (brauerLevel n (brauerSub n)) (brauerW n) a.1 (widx a) (fb a).1) →
          ∀ (U Pf Pb : Fin (brauerW n).length →
              Matrix (SReg G (brauerSub n) (brauerSub_le n)) (SReg G (brauerSub n) (brauerSub_le n)) ℂ),
            (∀ j, IsIterImpl G (brauerSub n) (brauerSub_le n) ((brauerW n).get j) (U j) (Pf j) (Pb j)
              (C₀ * (Nat.card (brauerLevel n n) : ℝ) ^ k₀ *
                ((Nat.card (brauerLevel n n) : ℝ) / Real.sqrt d + ε))) →
            ∀ f : brauerLevel n n → ℂ,
              vnorm (algorithmOne (brauerW n).length U Pf Pb *ᵥ
                    psiTwo G (brauerSub n) (brauerSub_le n) (brauerW n).length f widx fb -
                  psiTarget G (brauerSub n) (brauerSub_le n) (brauerW n).length f) ≤
                C * (Nat.card (brauerLevel n n) : ℝ) ^ k *
                  ((Nat.card (brauerLevel n n) : ℝ) / Real.sqrt d + ε) * vnorm f)) ∧
      (∀ (r s d : ℕ) (ε : ℝ), r ≤ s → 1 ≤ s → r + s < d + 2 → 0 < ε → ε ≤ 1 →
        (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (r + s) (walledLevel r (r + s)) d (walledBratteli r (r + s)),
          IsWalledOrthoBasis G →
        (∀ a : walledLevel r (r + s) (r + s), ∃ (j : Fin (walledW r s).length) (Db : Diagram (r + s)),
          Db ∈ walledLevel r (r + s) (walledSub r s) ∧ ((walledW r s).get j).apply Db = a.1) ∧
        (∀ (widx : walledLevel r (r + s) (r + s) → Fin (walledW r s).length)
            (fb : walledLevel r (r + s) (r + s) → walledLevel r (r + s) (walledSub r s)),
          (∀ a, IsLastPossible (walledLevel r (r + s) (walledSub r s)) (walledW r s) a.1 (widx a)
            (fb a).1) →
          ∀ (U Pf Pb : Fin (walledW r s).length →
              Matrix (SReg G (walledSub r s) (walledSub_le r s))
                (SReg G (walledSub r s) (walledSub_le r s)) ℂ),
            (∀ j, IsIterImpl G (walledSub r s) (walledSub_le r s) ((walledW r s).get j)
              (U j) (Pf j) (Pb j)
              (C₀ * (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) ^ k₀ *
                ((Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d + ε))) →
            ∀ f : walledLevel r (r + s) (r + s) → ℂ,
              vnorm (algorithmOne (walledW r s).length U Pf Pb *ᵥ
                    psiTwo G (walledSub r s) (walledSub_le r s) (walledW r s).length f widx fb -
                  psiTarget G (walledSub r s) (walledSub_le r s) (walledW r s).length f) ≤
                C * (Nat.card (walledLevel r (r + s) (r + s)) : ℝ) ^ k *
                  ((Nat.card (walledLevel r (r + s) (r + s)) : ℝ) / Real.sqrt d + ε) * vnorm f)) ∧
      (∀ (n d : ℕ) (ε : ℝ), 2 ≤ n → 2 * n < d + 2 → 0 < ε → ε ≤ 1 →
        (Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d ≤ 1 / 2 →
        ∀ G : ChainGT (2 * n) (partitionLevel n) d (partitionBratteli n), IsPaperBasisPartition G →
        (∀ a : partitionLevel n (2 * n), ∃ (j : Fin (partitionW n).length) (Db : Diagram n),
          Db ∈ partitionLevel n (2 * n - 2) ∧ ((partitionW n).get j).apply Db = a.1) ∧
        (∀ (widx : partitionLevel n (2 * n) → Fin (partitionW n).length)
            (fb : partitionLevel n (2 * n) → partitionLevel n (2 * n - 2)),
          (∀ a, IsLastPossible (partitionLevel n (2 * n - 2)) (partitionW n) a.1 (widx a)
            (fb a).1) →
          ∀ (U Pf Pb : Fin (partitionW n).length →
              Matrix (SReg G (2 * n - 2) (Nat.sub_le (2 * n) 2))
                (SReg G (2 * n - 2) (Nat.sub_le (2 * n) 2)) ℂ),
            (∀ j, IsIterImpl G (2 * n - 2) (Nat.sub_le (2 * n) 2) ((partitionW n).get j)
              (U j) (Pf j) (Pb j)
              (C₀ * (Nat.card (partitionLevel n (2 * n)) : ℝ) ^ k₀ *
                ((Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d + ε))) →
            ∀ f : partitionLevel n (2 * n) → ℂ,
              vnorm (algorithmOne (partitionW n).length U Pf Pb *ᵥ
                    psiTwo G (2 * n - 2) (Nat.sub_le (2 * n) 2) (partitionW n).length f widx fb -
                  psiTarget G (2 * n - 2) (Nat.sub_le (2 * n) 2) (partitionW n).length f) ≤
                C * (Nat.card (partitionLevel n (2 * n)) : ℝ) ^ k *
                  ((Nat.card (partitionLevel n (2 * n)) : ℝ) / Real.sqrt d + ε) * vnorm f)) := by sorry

end FoxmanQFT
