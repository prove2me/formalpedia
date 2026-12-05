-- Prove2me | Theorems.hex_45.hex_ab.Thm_MindUpload_OpenRI_tiedPermutationRejectionCount_exact
-- name    : MindUpload.OpenRI.tiedPermutationRejectionCount_exact
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T06:31:55.950669+00:00
-- url     : https://prove2.me/theorems/45ab353b-3f1b-5a6e-98b6-1add4ecf8ac5
-- title:
--   Exact loss of permutation-test size when the cutoff splits a tie block
-- statement:
--   Condition on a finite collection of $n>0$ exchangeable scores: each score position is equally likely to be designated as the observed position, even when several positions have the same score. Sort the scores $s_0\ge\cdots\ge s_{n-1}$, keeping duplicates as separate positions. The conservative upper-tail rank test rejects at position $i$ when the inclusive rank count $\#\{j:s_j\ge s_i\}$ is at most $k+1$, where $0\le k<n$. This corresponds to a nominal cutoff of $(k+1)/n$.
--
--   Let $[a,b]$ be the full consecutive block of positions tied with the score at index $k$. Prove that the exact number of observed positions that cause rejection is
--   $$
--   \begin{cases}
--   k+1, & b=k,\\
--   a, & b>k.
--   \end{cases}
--   $$
--   Thus the conditional rejection probability is that count divided by $n$, rather than necessarily the nominal cutoff. For example, on scores $(10,9,9,8)$ at cutoff $2/4$, only the score $10$ causes rejection, giving $1/4$. There is no tie breaking or randomization in this test. This is a check on finite-sample statistical reporting; it does not establish exchangeability for any actual experiment or justify an arbitrary fixed set of permutations.
-- source:
--   https://mind-upload.com/projects/openri/

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Group.Int

namespace MindUpload.OpenRI

theorem tiedPermutationRejectionCount_exact
    {n : ℕ} (score : Fin n → ℤ) (hs : Antitone score)
    (a k b : Fin n) (hab : a ≤ k ∧ k ≤ b)
    (hblock : ∀ j, score j = score k ↔ a ≤ j ∧ j ≤ b) :
    let rejected := Finset.univ.filter (fun i : Fin n =>
      (Finset.univ.filter (fun j : Fin n => score i ≤ score j)).card ≤ k.val + 1)
    rejected.card = if b = k then k.val + 1 else a.val := by sorry
end MindUpload.OpenRI
