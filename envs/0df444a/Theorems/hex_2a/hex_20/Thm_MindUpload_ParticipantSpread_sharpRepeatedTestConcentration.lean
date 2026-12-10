-- Prove2me | Theorems.hex_2a.hex_20.Thm_MindUpload_ParticipantSpread_sharpRepeatedTestConcentration
-- name    : MindUpload.ParticipantSpread.sharpRepeatedTestConcentration
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T14:08:07.86553+00:00
-- url     : https://prove2.me/theorems/2a20c427-e368-549d-a913-d0f05d06f8fc
-- title:
--   Sharp hidden participant heterogeneity in a pooled repeated-trial benchmark
-- statement:
--   A repeated-session held-out benchmark gives each of $m$ participants the same positive integer number $n$ of binary-scored trials. A release retains only the total number $K$ of successes, where $0\le K\le mn$. For participant $i$ let $x_i$ denote the unreported number of successes. The participant-level sum of squares is $Q=\sum_{i=1}^m x_i^2$. Write $K=qn+r$ with $0\le r<n$.
--
--   Prove that the exact maximum of $Q$ over integer counts $0\le x_i\le n$ with $\sum_i x_i=K$ is
--   $$
--   q n^2+r^2.
--   $$
--   This demands an attainable bound, including when $r=0$ or every trial succeeds. If $m>0$, the across-participant variance of the success fractions $x_i/n$, with denominator $m$, is $Q/(mn^2)-(K/(mn))^2$. Thus the result bounds how much heterogeneity a pooled benchmark can conceal without using any independence assumption. It does not estimate the actual heterogeneity, give a sampling confidence interval, or handle unequal trial counts. In the Lean statement, the list is the sequence of participant counts.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace MindUpload.ParticipantSpread

theorem sharpRepeatedTestConcentration (n m K : ℕ) (hn : 0 < n) (hK : K ≤ m*n) :
    let B := (K/n)*n^2+(K%n)^2
    (∀ xs : List ℕ, xs.length = m → (∀ x ∈ xs, x ≤ n) → xs.sum = K →
      (xs.map (fun x => x^2)).sum ≤ B) ∧
    (∃ xs : List ℕ, xs.length = m ∧ (∀ x ∈ xs, x ≤ n) ∧ xs.sum = K ∧
      (xs.map (fun x => x^2)).sum = B) := by sorry

end MindUpload.ParticipantSpread
