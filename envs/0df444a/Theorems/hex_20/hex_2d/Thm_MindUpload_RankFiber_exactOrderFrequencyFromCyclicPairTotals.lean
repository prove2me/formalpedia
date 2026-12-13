-- Prove2me | Theorems.hex_20.hex_2d.Thm_MindUpload_RankFiber_exactOrderFrequencyFromCyclicPairTotals
-- name    : MindUpload.RankFiber.exactOrderFrequencyFromCyclicPairTotals
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T08:37:09.527237+00:00
-- url     : https://prove2.me/theorems/202d39a0-ee3a-5a5f-96fb-2ee8ff807ff7
-- title:
--   Exact frequency range for a complete three-model ranking from pairwise win counts
-- statement:
--   The validation guide motivates comparing several models under matched conditions. Suppose each of $n$ benchmark conditions ranked three models $A,B,C$ in a strict total order, with no ties or missing comparisons. Only three cyclic pairwise win counts survived: $a$ for $A>B$, $b$ for $B>C$, and $c$ for $C>A$. Let $t$ be the reported number of conditions having the full order $A>B>C$.
--
--   Put $k=a+b+c-n$. Prove that some collection of complete rankings realizes all four counts if and only if
--   $$
--   \max(0,k-c)\le t\le k-\max(0,k-a)-\max(0,k-b).
--   $$
--   The interval is inclusive on the integer grid; if it is empty, no such rankings exist. For instance, when $n=6$ and $a=b=c=3$, the number of full $A>B>C$ rankings can be any integer from $0$ to $3$. Formally the six rankings are represented by counts of the three possible patterns with one cyclic win and the three patterns with two. This is a deterministic reporting check, not a way to infer independent trial counts or a claim that any model wins on new conditions.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Tactic.Ring

namespace MindUpload.RankFiber

-- sA,sB,sC count orders with exactly one clockwise win.
-- dA,dB,t count orders with exactly two, missing respectively AB, BC, CA.
theorem exactOrderFrequencyFromCyclicPairTotals (n a b c t : ℤ) :
    let k := a+b+c-n
    (∃ sA sB sC dA dB : ℤ,
      0 ≤ sA ∧ 0 ≤ sB ∧ 0 ≤ sC ∧ 0 ≤ dA ∧ 0 ≤ dB ∧ 0 ≤ t ∧
      sA+sB+sC+dA+dB+t = n ∧
      sA+dB+t = a ∧ sB+dA+t = b ∧ sC+dA+dB = c) ↔
    max 0 (k-c) ≤ t ∧ t ≤ k-max 0 (k-a)-max 0 (k-b) := by sorry

end MindUpload.RankFiber
