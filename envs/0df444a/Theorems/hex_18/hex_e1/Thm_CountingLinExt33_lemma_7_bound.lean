-- Prove2me | Theorems.hex_18.hex_e1.Thm_CountingLinExt33_lemma_7_bound
-- name    : CountingLinExt33.lemma_7_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:24:18.025712+00:00
-- url     : https://prove2.me/theorems/18e1c285-5976-5a02-9703-72ea4f150c6b
-- title:
--   Lemma 7 — $J_C=\prod_i|\mathcal I(P[C_i])|\le 33^{|C|/6}$
-- statement:
--   Let $P$ be a finite poset and let $C_1,\dots,C_t$ be a partition of a set $C$ into blocks, each of which contains a spanning star with $1$ to $5$ leaves in the comparability graph $G(P)$. Then a block $C_i$ of size $j+1$ satisfies $|\mathcal I(P[C_i])|\le 2^{j}+1\le 33^{|C_i|/6}$, and therefore
--   $$J_C:=\prod_{i=1}^{t}|\mathcal I(P[C_i])|\le 33^{|C|/6}.$$
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), Lemma 7, p. 8 (second sentence and the last paragraph of the proof)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem lemma_7_bound (n : ℕ) (P : PartialOrder (Fin n)) (C : Finset (Fin n))
    (blocks : Finset (Finset (Fin n)))
    (hblocks : IsStarPartition (comparability P) C blocks) :
    (∀ S ∈ blocks, idealCount P S ≤ 2 ^ (S.card - 1) + 1) ∧
    (∀ S ∈ blocks, (idealCount P S : ℝ) ≤ (33 : ℝ) ^ ((S.card : ℝ) / 6)) ∧
    (blockIdealProduct P blocks : ℝ) ≤ (33 : ℝ) ^ ((C.card : ℝ) / 6) := by sorry

end CountingLinExt33
