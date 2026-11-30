-- Prove2me | Theorems.hex_37.hex_a0.Thm_ColorfulSteinitz_barany_seminorm_example
-- name    : ColorfulSteinitz.barany_seminorm_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:01:14.538455+00:00
-- url     : https://prove2.me/theorems/37a0deee-2d05-5c71-bf86-90f1d5c31050
-- title:
--   Bárány Section 5: matrix Steinitz fails for non-symmetric seminorms ($U(A)\ge k-2$)
-- statement:
--   Let $d\ge1$ and let $K=\{x\in\mathbb R^d: x_t\ge-1\ (t\in[d]),\ \sum_tx_t\le2^d\}$. This is a compact convex set with $0$ in its interior, and it defines the non-symmetric seminorm $\|x\|_K=\min\{\tau\ge0:x\in\tau K\}$. Let $k,s$ be integers with $k\ge d+2$, $0\le s<d$ and $2^d-1=kd-s$ (Bárány takes $k=\lceil(2^d-1)/d\rceil$). Write $e=e_1+\dots+e_d$, $f=e_1+\dots+e_{\lfloor d/2\rfloor}$, $g=e-f$. Let $A=\{a^j_i\}$ be the $k\times d$ matrix with entries in $\mathbb R^d$ given by:
--
--   1. $a^j_i=2^{j-1}e_i-e$ for $j\le d$ (the block $A^*$);
--   2. $a^{d+1}_i=-f$ and $a^{d+2}_i=-g$ for $i\le s$;
--   3. $a^j_i=-e$ for all remaining entries.
--
--   Then:
--
--   1. $\sigma_d(A)=\sum_{j,i}a^j_i=0$;
--   2. every entry lies in $K$, i.e. has all coordinates $\ge-1$ and coordinate sum $\le2^d$, so $\|a^j_i\|_K\le1$;
--   3. for every row-permuted copy $C$ of $A$ and every column $i$, the column sum $S=\sum_jc^j_i$ has a coordinate $h$ with
--
--   $$S_h\le-(k-2).$$
--
--   Since $x\in\tau K$ forces $x_h\ge-\tau$, item 3 gives $\|\sigma_1(C)\|_K\ge k-2$ for every row-permuted copy, so $U(A)\ge k-2\approx2^d/d$. This is Bárány's Section 5 example. It shows that Theorems 1.1 and 1.3 (bounds polynomial in $d$, independent of $k$) do not extend to non-symmetric seminorms.
--
--   **Formalization Note** Rows and columns are $0$-indexed: row $j<d$ is $2^je_i-e$, rows $d$ and $d+1$ are the two modified rows. The matrix is given by the single entry formula $a^j_i(t)=[j<d,\ i=t]\,2^j-1+[i<s \text{ and } ((j=d,\ t\ge\lfloor d/2\rfloor)\text{ or }(j=d+1,\ t<\lfloor d/2\rfloor))]$. The seminorm lower bound is stated through the coordinate inequality.
-- source:
--   I. Bárány, A matrix version of the Steinitz lemma, arXiv:2308.10102v2, Section 5 'Non-symmetric seminorms', pp. 5–6: K = {x : −1 ≤ x_i, Σ x_i ≤ M}, M = 2^d; a^j_i = 2^{j−1}e_i − e for i, j ∈ [d]; b^j_i = −e; k = ⌈(2^d−1)/d⌉, 2^d − 1 = kd − s; a^{d+1}_i = −f, a^{d+2}_i = −g for i ∈ [s]; '... Thus ∥S∥ ≥ k − 2 in both cases and since σ_1(C) = S we have U(A) ≥ ∥σ_1(C)∥ ≥ ⌈(2^d−1)/d⌉ − 2.'

import Mathlib

namespace ColorfulSteinitz

theorem barany_seminorm_example (d k s : ℕ) (hk : d + 2 ≤ k) (hsd : s < d) (hs : 2 ^ d - 1 + s = k * d)
    (A : Fin k → Fin d → (Fin d → ℝ))
    (hA : ∀ j i t, A j i t =
      (if (j : ℕ) < d ∧ i = t then (2 : ℝ) ^ (j : ℕ) else 0) - 1 +
      (if (i : ℕ) < s ∧ (((j : ℕ) = d ∧ d / 2 ≤ (t : ℕ)) ∨ ((j : ℕ) = d + 1 ∧ (t : ℕ) < d / 2))
        then 1 else 0)) :
    (∑ j, ∑ i, A j i = 0) ∧
    (∀ j i, (∀ t, -1 ≤ A j i t) ∧ ∑ t, A j i t ≤ 2 ^ d) ∧
    ∀ (π : Fin k → Equiv.Perm (Fin d)) (c : Fin d),
      ∃ h : Fin d, (∑ j, A j (π j c)) h ≤ -((k : ℝ) - 2) := by
  sorry

end ColorfulSteinitz
