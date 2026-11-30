-- Prove2me | Theorems.hex_13.hex_8d.Thm_SubsetSumPartialMatch_SubsetSum_att_pipeline
-- name    : SubsetSumPartialMatch.SubsetSum.att_pipeline
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:03:10.346223+00:00
-- url     : https://prove2.me/theorems/138d14f0-03f5-413f-baab-93bdd78b3c69
-- title:
--   Composing the two stages of one attempt on the RAM
-- statement:
--   Let $E$ and $Q$ be deterministic programs of the log-cost RAM. There is a deterministic program $P$ and a constant $c>0$ such that for every attempt input $x=(z,\tau,w,\alpha,\beta)$ (an instance of length $n$ followed by three words) on which $E$ outputs $o_E$ within cost $T_E$:
--
--   1. if $o_E$ is the abort word $[-1]$ or $n=0$, then $P$ outputs `no solution` $=[0]$ within cost
--   $$c\,(n+1)\,(T_E+|x|+|o_E|+1)\,\bigl(\log_2(T_E+|x|+|o_E|+2)+1\bigr);$$
--   2. otherwise, if $n>0$ and $Q$ outputs $o_Q$ on input $o_E$ within cost $T_Q$, then $P$ outputs $1$ followed by the first $n$ words of $o_Q$ after its head when the head of $o_Q$ is $1$, and `no solution` otherwise, within cost
--   $$c\,(n+1)\,(T_E+T_Q+|x|+|o_E|+1)\,\bigl(\log_2(T_E+T_Q+|x|+|o_E|+2)+1\bigr).$$
--
--   Here $|x|$ is the bit length of $x$ and $|o_E|$ the number of words of $o_E$. This is the program-level composition of the two stages of one attempt of Theorem 2.2 (record generation, then recovery by partial match); truncating the witness to $n$ entries converts a solution of the zero-padded instance back into a solution of the original one.
--
--   **Formalization Note** `Outputs` and `CostWithin` are those of the mission's RAM, with the blank random tape; $|x|$ is `wordsLen (attWords z τ w α β)`.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, 'Putting things together', p. 14: an attempt in layer s draws h, generates the surviving records by Lemma 2.7, and runs Lemma 2.8.

import Mathlib
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface
namespace SubsetSumPartialMatch.SubsetSum

/-- Composition of the two stages of one attempt (proof of Theorem 2.2, p. 14: "an attempt draws
`h`, generates the surviving records by Lemma 2.7, and runs Lemma 2.8"). For deterministic
programs `E` (record generation) and `Q` (recovery) there is a deterministic program `P` that, on
an attempt input `x = attWords z τ w α β` of an instance of length `n`:
1. if `E` outputs `abortWords` on `x`, or `n = 0`, outputs `no solution`;
2. otherwise runs `Q` on the output `o_E` of `E`, and outputs `1` followed by the first `n`
   words after the head of `Q`'s output `o_Q` when the head of `o_Q` is `1`, and `no solution`
   otherwise;
with cost `c (n+1)(T_E + T_Q + |x| + |o_E| + 1)(log₂(T_E + T_Q + |x| + |o_E| + 2) + 1)`, where
`|x|` is the bit length of `x` and `|o_E|` the number of words of `o_E`. -/
theorem att_pipeline (E Q : Program) (hE : Deterministic E) (hQ : Deterministic Q) :
    ∃ P : Program, Deterministic P ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ) (oE : List ℤ) (TE : ℝ),
        Outputs E blankTape (attWords z τ w α β) oE →
        CostWithin E blankTape (attWords z τ w α β) TE →
        ((oE = abortWords ∨ n = 0) →
          Outputs P blankTape (attWords z τ w α β) noSolutionWords ∧
          CostWithin P blankTape (attWords z τ w α β)
            (c * ((n : ℝ) + 1) * (TE + wordsLen (attWords z τ w α β) + oE.length + 1) *
              (Real.logb 2 (TE + wordsLen (attWords z τ w α β) + oE.length + 2) + 1))) ∧
        (oE ≠ abortWords → 0 < n → ∀ (oQ : List ℤ) (TQ : ℝ),
          Outputs Q blankTape oE oQ → CostWithin Q blankTape oE TQ →
          Outputs P blankTape (attWords z τ w α β)
              (if oQ.head? = some 1 then 1 :: (oQ.drop 1).take n else noSolutionWords) ∧
          CostWithin P blankTape (attWords z τ w α β)
            (c * ((n : ℝ) + 1) * (TE + TQ + wordsLen (attWords z τ w α β) + oE.length + 1) *
              (Real.logb 2 (TE + TQ + wordsLen (attWords z τ w α β) + oE.length + 2) + 1))) := by
  sorry

end SubsetSumPartialMatch.SubsetSum
