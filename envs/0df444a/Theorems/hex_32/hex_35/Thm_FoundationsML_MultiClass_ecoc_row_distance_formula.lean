-- Prove2me | Theorems.hex_32.hex_35.Thm_FoundationsML_MultiClass_ecoc_row_distance_formula
-- name    : FoundationsML.MultiClass.ecoc_row_distance_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:42:15.636499+00:00
-- url     : https://prove2.me/theorems/323593f0-f021-5035-b8bc-124b15102fbb
-- title:
--   Generalized Hamming distance of code rows: $\Delta(\mathbf u,\mathbf v)=(\ell-\mathbf u\cdot\mathbf v)/2$
-- statement:
--   This is the generalized Hamming distance between rows of a coding matrix, defined on p. 121 of Allwein, Schapire and Singer (2000). The lemma proves the two equalities in its display.
--
--   **Setting.** Let $\ell\in\mathbb N$ and let $\mathbf u,\mathbf v\in\{-1,0,+1\}^\ell$ be two rows of a coding matrix. Their distance is
--   $$\Delta(\mathbf u,\mathbf v)=\sum_{s=1}^\ell\begin{cases}0&\text{if }u_s=v_s\wedge u_s\ne0\wedge v_s\ne0,\\1&\text{if }u_s\ne v_s\wedge u_s\ne0\wedge v_s\ne0,\\1/2&\text{if }u_s=0\vee v_s=0.\end{cases}$$
--
--   **Statement.**
--   $$\Delta(\mathbf u,\mathbf v)=\sum_{s=1}^\ell\frac{1-u_sv_s}2=\frac{\ell-\mathbf u\cdot\mathbf v}2.$$
--
--   This identity turns the minimum row distance $\rho=\min_{r_1\ne r_2}\Delta(\mathbf M(r_1),\mathbf M(r_2))$ of Eq. (6) into an inner-product quantity. That is the form used in the proofs of Theorem 1 and Corollary 2, and in computing $\rho$ for specific codes.
--
--   **Formalization Note.** Rows are real-valued functions on `Fin ℓ` whose entries are each $-1$, $0$ or $1$. The case split checks the zero case first, which matches the three cases above.
-- source:
--   Allwein, Schapire, Singer, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1 (2000), https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, p. 121, Section 4, definition of Delta(u,v) (display before Eq. (6))

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_row_distance_formula (ℓ : ℕ) (u v : Fin ℓ → ℝ)
    (hu : ∀ s, u s = -1 ∨ u s = 0 ∨ u s = 1) (hv : ∀ s, v s = -1 ∨ v s = 0 ∨ v s = 1) :
    (∑ s, (if u s = 0 ∨ v s = 0 then (1 / 2 : ℝ) else if u s = v s then 0 else 1)) =
        ∑ s, (1 - u s * v s) / 2 ∧
      ∑ s, (1 - u s * v s) / 2 = (ℓ - ∑ s, u s * v s) / 2 := by sorry

end FoundationsML.MultiClass
