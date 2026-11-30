-- Prove2me | Theorems.hex_21.hex_4e.Thm_FullHolant_Supplement_theorem_F_6_27_logical_full_support
-- name    : FullHolant.Supplement.theorem_F_6_27_logical_full_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:28:22.173131+00:00
-- url     : https://prove2.me/theorems/214ee688-7fb6-518b-a4a7-9cdf29847599
-- title:
--   Theorem F.6.27 (proof) — merged cosets have $2^{r-1}$ points, cover $\mathbb F_2^r$ for $r\ge3$, and force full support of the logical tensor
-- statement:
--   Let $r\ge3$ and let $h:\mathbb F_2^r\to\mathbb C$. For distinct coordinates $i\ne j$ write
--   $$C_{ij}=\{t\in\mathbb F_2^r: t_i=t_j\}$$
--   for the merged coset. Then:
--
--   1. **(coset size)** $|C_{ij}|=2^{r-1}$ for every $i\ne j$;
--   2. **(covering)** every $t\in\mathbb F_2^r$ lies in some $C_{ij}$ with $i\ne j$, that is, it has two equal coordinates;
--   3. **(full support)** if, for every $i\ne j$, the set $\{t\in C_{ij}:h(t)\ne0\}$ has at least $2^{r-1}$ points, then $h(t)\ne0$ for every $t\in\mathbb F_2^r$.
--
--   In the proof of Theorem F.6.27, $h$ is the logical coefficient tensor on the common bits of the perfect equality matching $W_f=\{E_1,\dots,E_r\}$. Contracting one variable of $E_i$ against one of $E_j$ gives a nonzero contraction whose matching support has $2^{r-1}$ points and lies in $C_{ij}$, so the two sets coincide. Item 3 then gives $h$ full support, which is the input to the rank-one factorization of Lemma F.6.26.
--
--   **Formalization Note.** Strings in $\mathbb F_2^r$ are Boolean functions on `Fin r`, and point counts are cardinalities of filtered `Finset.univ`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 2 ('Its support is contained in the matching coset obtained by merging E_i, E_j. Both this coset and the contraction's matching support have 2^{r−1} points, so they coincide. ... Every assignment in F_2^r has two equal coordinates, so these restrictions cover F_2^r and h has full support.'), p.F-50 (PDF p.68).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem theorem_F_6_27_logical_full_support {r : ℕ} (hr : 3 ≤ r) (h : (Fin r → Bool) → ℂ) :
    (∀ i j : Fin r, i ≠ j →
      (Finset.univ.filter fun t : Fin r → Bool => t i = t j).card = 2 ^ (r - 1)) ∧
    (∀ t : Fin r → Bool, ∃ i j : Fin r, i ≠ j ∧ t i = t j) ∧
    ((∀ i j : Fin r, i ≠ j →
        2 ^ (r - 1) ≤ (Finset.univ.filter fun t : Fin r → Bool => t i = t j ∧ h t ≠ 0).card) →
      ∀ t, h t ≠ 0) := by sorry

end FullHolant.Supplement
