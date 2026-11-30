-- Prove2me | Theorems.hex_00.hex_ec.Thm_FoundationsML_MultiClass_ecoc_hamming_decoding_training_error_bound
-- name    : FoundationsML.MultiClass.ecoc_hamming_decoding_training_error_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:14:56.672245+00:00
-- url     : https://prove2.me/theorems/00ec625a-45a2-4f30-94a4-a34267ac80fe
-- title:
--   ECOC with Hamming decoding: training error bounds (Allwein–Schapire–Singer, Cor. 2)
-- statement:
--   This is the training-error bound for error-correcting output codes with Hamming decoding (Allwein, Schapire and Singer, 2000, Corollary 2).
--
--   Let $M\in\{-1,0,+1\}^{\mathcal Y\times c}$ be a coding matrix, and let $\rho>0$ be a lower bound on the generalized Hamming distance $\Delta(M(r),M(r'))=\sum_s\frac{1-M(r,s)M(r',s)}2$ between distinct rows. Let $f_1,\dots,f_c:\mathcal X\to\mathbb R$ be real-valued hypotheses. Let $h$ be a Hamming decoder, i.e. $h(x)$ minimizes over $r$ the quantity
--   $$
--   d_H(M(r),f(x))=\sum_{s=1}^c\frac{1-\mathrm{sign}(M(r,s)f_s(x))}2,
--   $$
--   where $\mathrm{sign}(0)=0$. For a sample $(x_1,y_1),\dots,(x_m,y_m)$ with $m\ge1$:
--
--   1. the training error satisfies
--   $$
--   \frac1m\bigl|\{i:h(x_i)\ne y_i\}\bigr|\le\frac1{m\rho}\sum_{i=1}^m\sum_{s=1}^c\bigl(1-\mathrm{sign}(M(y_i,s)f_s(x_i))\bigr);
--   $$
--   2. if $L:\mathbb R\to[0,\infty)$ is a loss with $L(z)\ge L(0)>0$ for all $z<0$, $c\ge1$, and $\bar\varepsilon=\frac1{mc}\sum_i\sum_sL(M(y_i,s)f_s(x_i))$ is the average binary loss, then
--   $$
--   \frac1m\bigl|\{i:h(x_i)\ne y_i\}\bigr|\le\frac{2c\,\bar\varepsilon}{\rho\,L(0)} .
--   $$
--
--   Compared with loss-based decoding (Theorem 1 of the same paper), Hamming decoding ignores the magnitudes of the predictions, and its bound is weaker by a factor $2$. This is one of the empirical-error bounds for ECOC cited in the chapter notes.
-- source:
--   Allwein, Schapire, Singer (2000), Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 4, Corollary 2, Eqs. (4), (10), (11), pp. 123-124; cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed.), Section 9.6 Chapter notes, p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_hamming_decoding_training_error_bound {X Y : Type*} [DecidableEq Y] {m c : ℕ} (hm : 0 < m)
    (M : Y → Fin c → ℝ) (hM : ∀ r s, M r s = -1 ∨ M r s = 0 ∨ M r s = 1)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (f : Fin c → X → ℝ) (h : X → Y)
    (hdec : ∀ x l, ∑ s, (1 - Real.sign (M (h x) s * f s x)) / 2 ≤
      ∑ s, (1 - Real.sign (M l s * f s x)) / 2)
    (x : Fin m → X) (y : Fin m → Y) :
    ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
      1 / ((m : ℝ) * ρ) * ∑ i, ∑ s, (1 - Real.sign (M (y i) s * f s (x i))) ∧
    (∀ L : ℝ → ℝ, (∀ z, 0 ≤ L z) → 0 < L 0 → (∀ z, z < 0 → L 0 ≤ L z) → 0 < c →
      ((Finset.univ.filter fun i => h (x i) ≠ y i).card : ℝ) / m ≤
        2 * (c : ℝ) * ((1 / ((m : ℝ) * c)) * ∑ i, ∑ s, L (M (y i) s * f s (x i))) /
          (ρ * L 0)) := by sorry

end FoundationsML.MultiClass
