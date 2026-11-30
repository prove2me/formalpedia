-- Prove2me | Theorems.hex_43.hex_3f.Thm_FoundationsML_MultiClass_output_code_first_column_loss_and_top_selection
-- name    : FoundationsML.MultiClass.output_code_first_column_loss_and_top_selection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:18:07.632415+00:00
-- url     : https://prove2.me/theorems/433fbd9e-3a40-5c7b-957a-53e27c3f2eaa
-- title:
--   Best first output-code column: $\xi_S=\sum_r a_r^{u_r}/w^{u_r}$ and top-$w^+$ selection is optimal (Crammer–Singer, Theorem 1)
-- statement:
--   This formalizes the computation behind Theorem 1 of Crammer and Singer (*On the learnability and design of output codes for multiclass problems*, COLT 2000, Section 3, p. 37; journal version Machine Learning 47, 2002). It concerns choosing the first column $\bar u\in\{-1,+1\}^k$ of an output code when the first binary classifier $h_1$ is already given. The empirical loss has a closed form, and for a fixed number $w^+$ of $+1$ entries the optimal column puts $+1$ on the $w^+$ classes with the largest scores. Sorting therefore finds the best column.
--
--   **Setting.** Let $(x_1,y_1),\dots,(x_m,y_m)$ be labelled examples with $y_i\in\{1,\dots,k\}$, and let $h_i=h_1(x_i)\in\{-1,+1\}$. For a column $\bar u$:
--
--   1. $H(x_i)=\{r:u_r=h_i\}$ is the set of labels consistent with $h_i$; its size is $w^{h_i}$, where $w^b=|\{r:u_r=b\}|$;
--   2. $a_r^b=\frac1m|\{i:y_i=r,\ h_i=b\}|$;
--   3. the empirical score (3) is
--   $$
--   \xi_S(\bar u)=\frac1m\sum_{i=1}^m\frac{[\![y_i\in H(x_i)]\!]}{|H(x_i)|}=1-\epsilon_S .
--   $$
--
--   **Statement.**
--
--   1. (Eq. (5)) For every column $\bar u$,
--   $$
--   \xi_S(\bar u)=\sum_{r=1}^k\begin{cases}a_r^+/w^+&u_r=+1,\\ a_r^-/w^-&u_r=-1.\end{cases}
--   $$
--   2. (Optimal column for fixed $w^+$) Let $\bar u$ and $\bar u'$ have the same number $w^+$ of $+1$ entries. Suppose $\bar u$ puts $+1$ on classes with the largest values of
--   $$
--   g_r=\frac{a_r^+}{w^+}-\frac{a_r^-}{w^-},
--   $$
--   that is, $g_{r'}\le g_r$ whenever $u_r=+1$ and $u_{r'}=-1$. Then $\xi_S(\bar u')\le\xi_S(\bar u)$.
--
--   Maximizing $\xi_S$ minimizes the empirical loss $\epsilon_S$. Enumerating $w^+\in\{1,\dots,k-1\}$ and sorting $g$ therefore finds the best first column in time $O(m+k^2\log k)$, which is the content of Theorem 1.
-- source:
--   Crammer and Singer, On the Learnability and Design of Output Codes for Multiclass Problems, COLT 2000, https://www.learningtheory.org/colt2000/papers/CrammerSinger.pdf, Section 3, p. 37, Eqs. (3)-(6) and Theorem 1 (journal version: Machine Learning 47:201-233, 2002)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem output_code_first_column_loss_and_top_selection {m k : ℕ} (y : Fin m → Fin k) (h : Fin m → Bool) :
    let cnt : (Fin k → Bool) → Bool → ℝ := fun u b => ((univ.filter fun r => u r = b).card : ℝ)
    let a : Fin k → Bool → ℝ := fun r b =>
      ((univ.filter fun i => y i = r ∧ h i = b).card : ℝ) / m
    let ξ : (Fin k → Bool) → ℝ := fun u =>
      (1 / m) * ∑ i, (if u (y i) = h i then 1 / cnt u (h i) else 0)
    (∀ u, ξ u = ∑ r, a r (u r) / cnt u (u r)) ∧
    (∀ u u', cnt u' true = cnt u true →
      (∀ r r', u r = true → u r' = false →
        a r' true / cnt u true - a r' false / cnt u false ≤
          a r true / cnt u true - a r false / cnt u false) →
      ξ u' ≤ ξ u) := by sorry

end FoundationsML.MultiClass
