-- Prove2me | Theorems.hex_47.hex_f7.Thm_FoundationsML_MultiClass_ecoc_complete_code_training_error_bound
-- name    : FoundationsML.MultiClass.ecoc_complete_code_training_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:16:02.740037+00:00
-- url     : https://prove2.me/theorems/47f7686e-8520-44af-b002-46ac111d4a43
-- title:
--   Complete code: training error $\le \frac{2^{k-1}-1}{2^{k-2}}\,\bar\varepsilon/L(0) < 2\bar\varepsilon/L(0)$
-- statement:
--   This is the training-error guarantee of loss-based decoding with the **complete code**, discussed in Section 6 of Allwein, Schapire and Singer (2000). It combines Theorem 1 of the paper with the row distance $\rho=(\ell+1)/2=2^{k-2}$ of the complete code.
--
--   **Setting.**
--   1. Let $k\ge2$. The complete code has one column for each non-trivial partition of $\{1,\dots,k\}$ into two nonempty parts, and $\ell$ is the number of columns.
--   2. The columns are listed through a bijection between $\{1,\dots,\ell\}$ and the Boolean vectors $v$ with $v(1)=1$ and some $v(i)=0$. Column $s$ assigns $M(r,s)=+1$ if $v_s(r)=1$ and $M(r,s)=-1$ otherwise.
--   3. $L$ is a nonnegative margin loss with $L(0)>0$ satisfying condition (7), $L(z)+L(-z)\ge2L(0)$.
--   4. $f_1,\dots,f_\ell$ are the real-valued binary predictors, and $H$ is any loss-based decoder: $H(x)$ minimizes $\sum_sL(M(r,s)f_s(x))$ over $r$.
--   5. On a sample $(x_1,y_1),\dots,(x_m,y_m)$ with $m\ge1$, the average binary loss is
--   $$\bar\varepsilon=\frac1{m\ell}\sum_{i=1}^m\sum_{s=1}^\ell L\big(M(y_i,s)f_s(x_i)\big).$$
--
--   **Statement.**
--   1. $\ell=2^{k-1}-1$.
--   2. The training error of $H$ satisfies
--   $$\frac{|\{i:H(x_i)\ne y_i\}|}{m}\le\frac{\ell}{2^{k-2}}\cdot\frac{\bar\varepsilon}{L(0)}.$$
--   3. In particular, either the training error is $0$, or it is strictly less than $2\bar\varepsilon/L(0)$.
--
--   So, for every number of classes, the complete code converts average binary loss into multiclass training error with a factor below $2$. The one-against-all code, whose rows are at distance $2$, has factor $k/2$. This makes precise the paper's remark that the complete code has good error-correcting properties, at the price of $2^{k-1}-1$ binary problems that may be harder to learn.
--
--   **Formalization Note.** Labels are `Fin k`, and the first label is index $0$. The bijection `e` from `Fin ℓ` onto the column type is arbitrary, so the result holds for every ordering of the columns.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 6, pp. 133-134 (complete code, rho = (l+1)/2 = 2^{k-2}, 'its empirical error bound according to Theorem 1'), with Theorem 1, p. 120

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_complete_code_training_error_bound {X : Type*} {m k : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (c : ℕ)
    (e : Fin c ≃ {v : Fin k → Bool // v ⟨0, by omega⟩ = true ∧ ∃ i, v i = false})
    (L : ℝ → ℝ) (hL0 : ∀ z, 0 ≤ L z) (hLsym : ∀ z, 2 * L 0 ≤ L z + L (-z)) (hLpos : 0 < L 0)
    (f : Fin c → X → ℝ) (h : X → Fin k)
    (hdec : ∀ x l, ∑ s, L ((if (e s).1 (h x) then (1 : ℝ) else -1) * f s x) ≤
      ∑ s, L ((if (e s).1 l then (1 : ℝ) else -1) * f s x))
    (x : Fin m → X) (y : Fin m → Fin k) :
    c = 2 ^ (k - 1) - 1 ∧
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
      ((c : ℝ) / 2 ^ (k - 2)) * ((1 / ((m : ℝ) * c)) *
        ∑ i, ∑ s, L ((if (e s).1 (y i) then (1 : ℝ) else -1) * f s (x i))) / L 0 ∧
    (((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m <
      2 * ((1 / ((m : ℝ) * c)) *
        ∑ i, ∑ s, L ((if (e s).1 (y i) then (1 : ℝ) else -1) * f s (x i))) / L 0 ∨
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m = 0) := by sorry

end FoundationsML.MultiClass
