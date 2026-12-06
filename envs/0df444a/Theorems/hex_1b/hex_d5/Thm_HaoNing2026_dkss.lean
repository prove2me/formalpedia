-- Prove2me | Theorems.hex_1b.hex_d5.Thm_HaoNing2026_dkss
-- name    : HaoNing2026.dkss
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T07:19:53.231398+00:00
-- url     : https://prove2.me/theorems/1bd573fd-f96d-5742-a9dc-e9d6179dda1f
-- title:
--   Theorem 1.2 (the DKSS conjecture)
-- statement:
--   Let $Z$ be a finite abelian group with $|Z|>1$ and $1\le k<p(Z)$. If $a_1,\dots,a_k\in Z$ are distinct and $b_1,\dots,b_k\in Z$ are arbitrary, then there is a permutation $\sigma$ of the indices such that the sums $a_i+b_{\sigma(i)}$ are pairwise distinct.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), Conjecture 1.1 and Theorem 1.2

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

namespace HaoNing2026

theorem dkss {Z : Type*} [AddCommGroup Z] [Fintype Z] [Nontrivial Z] (k : ℕ) (hk1 : 1 ≤ k) (hk : k < leastPrimeDivisor Z)
    (a : Fin k → Z) (ha : Function.Injective a) (b : Fin k → Z) : HasDistinctSums a b := by sorry

end HaoNing2026
