-- Prove2me | Theorems.hex_05.hex_53.Thm_ChenCapacityTerminals_Exact_AppB_construction_counts
-- name    : ChenCapacityTerminals.Exact.AppB.construction_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:55.368643+00:00
-- url     : https://prove2.me/theorems/0553cab5-aff7-5a37-8551-5a073dbd6652
-- title:
--   Proposition B.1: $|C_i|=5\cdot2^i-2$, $|W_i|<d$, $|X|$ per copy $(h+1)d-2$, excess $(k-j)(3j-2)$
-- statement:
--   These are the counting facts of the construction in Proposition B.1 (a unique optimum attaining the logarithmic loss), with $d=2^{h+2}$.
--
--   Start from the core $C_0=\{x,p,q\}$. Block $i$ has $|W_i|=|C_{i-1}|+1$ vertices, and $C_i=C_{i-1}\cup W_i\cup\{o_i\}$. Writing $c_i=|C_i|$, this means
--   $$c_0=3,\qquad c_{i+1}=c_i+(c_i+1)+1 .$$
--   Then:
--
--   1. $|C_i|=5\cdot 2^i-2$ for all $i$;
--   2. $|W_i|=c_{i-1}+1<d=2^{h+2}$ for $1\le i\le h$;
--   3. per copy, the optimal side $X$ contains $d-2$ vertices at the seed (the seed $x$ with its $d-3$ leaves) and $d$ vertices at each of the $h$ blocks (with their leaves), so
--   $$(d-2)+hd=(h+1)d-2,$$
--   and over the $k=2d$ copies $|X|=2d\bigl((h+1)d-2\bigr)$;
--   4. for $0<j<k$ present seeds, the cut value is at least $2j+3j(k-j)$, and its excess over $L=2k$ is
--   $$2j+3j(k-j)-2k=(k-j)(3j-2),$$
--   which is positive.
--
--   These are the statements "$|C_i|=5\cdot 2^i-2$ and $|W_i|<d$", "$|X|=2d((h+1)d-2)$" and "its excess over $L$ is $(k-j)(3j-2)>0$" of Appendix B.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1: construction step 2 ('Thus |Ci| = 5·2^i − 2 and |Wi| < d'), the statement |X| = 2d((h + 1)d − 2), and 'The optimal cut' ('Its excess over L is (k − j)(3j − 2) > 0').

import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppB

theorem construction_counts (h : ℕ) (c : ℕ → ℕ) (hc0 : c 0 = 3) (hcs : ∀ i, c (i + 1) = c i + (c i + 1) + 1) :
    (∀ i, c i + 2 = 5 * 2 ^ i) ∧
    (∀ i, 1 ≤ i → i ≤ h → c (i - 1) + 1 < 2 ^ (h + 2)) ∧
    (2 ^ (h + 2) - 2) + h * 2 ^ (h + 2) = (h + 1) * 2 ^ (h + 2) - 2 ∧
    ∀ k j : ℤ, 2 * j + 3 * j * (k - j) - 2 * k = (k - j) * (3 * j - 2) := by sorry

end ChenCapacityTerminals.Exact.AppB
