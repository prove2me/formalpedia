-- Prove2me | Theorems.hex_0c.hex_4c.Thm_FullHolant_Supplement_lemma_F_6_19_phase_count
-- name    : FullHolant.Supplement.lemma_F_6_19_phase_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:21:00.729953+00:00
-- url     : https://prove2.me/theorems/0c4c2c5d-d2cd-571f-8717-a56330d85037
-- title:
--   Theorem F.6.19 (proof) — $(N-1)|U|\le4N$, so a complement-closed union of contraction supports has at most two pairs for $N\ge5$
-- statement:
--   This is the counting step at the start of the proof of Theorem F.6.19 (Arity-six factorization from contractions).
--
--   Let $A,B$ be complex arrays on a finite index set $Y$, the two slices of a Walsh tensor after fixing $x_i\oplus x_j=\xi$. For a phase $s$, the normalized contraction is $q_s=A-sB$. Let $\Phi$ be a finite set of $N$ phases. Suppose every $q_s$, $s\in\Phi$, is supported on at most four points, as is the case when each nonzero contraction lies in $\mathcal B_N([4])$. Put
--   $$U=\operatorname{supp}(A)\cup\operatorname{supp}(B)=\bigcup_{s}\operatorname{supp}(q_s).$$
--   1. Each point of $U$ stays in the support of $q_s$ for at least $N-1$ phases, so
--   $$(N-1)\,|U|\le 4N.$$
--   2. Let $c$ be a fixed-point-free involution of $Y$ (complementation) with $c(U)\subseteq U$, so $U$ is complement-closed. If $N\ge5$, then $|U|\le4$. Thus $U$ is empty or consists of at most two complementary pairs.
--
--   For $N=3$ the bound in item 1 allows $|U|\le6$. The same conclusion is then supplied by the computer-assisted classification Theorem F.A.2(i).
--
--   **Formalization Note.** The phase set is an arbitrary finite set $\Phi\subseteq\mathbb C$ with $N=|\Phi|$; distinctness of the phases is all that is used. The support of $q_s$ is the set of $y$ with $A(y)-sB(y)\ne0$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.19, first paragraph ('Each nonzero coordinate remains nonzero at at least N-1 phases, while every nonzero contraction has four support points. Thus (N-1)|U| <= 4N. Moreover U is complement-closed. For N >= 5 it is therefore empty or consists of at most two complementary pairs.'), p.F-43 (PDF p.61).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_19_phase_count {Y : Type} [Fintype Y] [DecidableEq Y] (A B : Y → ℂ) (Φ : Finset ℂ)
    (hsupp : ∀ s ∈ Φ, (univ.filter (fun y => A y - s * B y ≠ 0)).card ≤ 4) :
    (Φ.card - 1) * (univ.filter (fun y => A y ≠ 0 ∨ B y ≠ 0)).card ≤ 4 * Φ.card ∧
    ∀ c : Y → Y, (∀ y, c (c y) = y) → (∀ y, c y ≠ y) →
      (∀ y, (A y ≠ 0 ∨ B y ≠ 0) → (A (c y) ≠ 0 ∨ B (c y) ≠ 0)) → 5 ≤ Φ.card →
      (univ.filter (fun y => A y ≠ 0 ∨ B y ≠ 0)).card ≤ 4 := by sorry

end FullHolant.Supplement
