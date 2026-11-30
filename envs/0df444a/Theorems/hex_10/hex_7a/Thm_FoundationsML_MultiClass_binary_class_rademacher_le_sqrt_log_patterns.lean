-- Prove2me | Theorems.hex_10.hex_7a.Thm_FoundationsML_MultiClass_binary_class_rademacher_le_sqrt_log_patterns
-- name    : FoundationsML.MultiClass.binary_class_rademacher_le_sqrt_log_patterns
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:50:00.183171+00:00
-- url     : https://prove2.me/theorems/107a1b77-6abb-56c2-9cff-cbb2575d250e
-- title:
--   $\widehat{\mathfrak R}_S(H)\le\sqrt{2\log N/m}$ for $\{\pm1\}$-valued $H$ with $N$ patterns on $S$ (Massart; growth-function bound)
-- statement:
--   This is the growth-function bound on the Rademacher complexity of a binary-valued class, in the per-sample form used by Cortes, Mohri and Syed (*Deep Boosting*, ICML 2014, Section 4) to make their learning bound computable. It is Massart's lemma (Theorem 3.7 of Mohri, Rostamizadeh and Talwalkar, *Foundations of Machine Learning*) applied as in their Corollary 3.8.
--
--   **Setting.** Let $H$ be a nonempty family of functions $Z\to\{-1,+1\}$ and let $S=(z_1,\dots,z_m)$, $m\ge1$, be a sample. Let $P\subseteq\{-1,+1\}^m$ be a finite set of sign vectors containing every pattern $(h(z_1),\dots,h(z_m))$, $h\in H$; for example, the set of all such patterns, whose size is at most the growth function $\Pi_H(m)$. Let
--   $$\widehat{\mathfrak R}_S(H)=\mathbb E_\sigma\Big[\sup_{h\in H}\frac1m\sum_{i=1}^m\sigma_ih(z_i)\Big],$$
--   with $\sigma$ uniform on $\{\pm1\}^m$, be the empirical Rademacher complexity.
--
--   **Statement.**
--   $$
--   \widehat{\mathfrak R}_S(H)\le\sqrt{\frac{2\log|P|}{m}} .
--   $$
--   In particular $\widehat{\mathfrak R}_S(H)\le\sqrt{2\log\Pi_H(m)/m}$, and taking expectations over $S$ gives $\mathfrak R_m(H)\le\sqrt{2\log\Pi_H(m)/m}$.
--
--   This turns the complexity terms $\mathfrak R_m(H_k)$ of the DeepBoost bounds into explicit quantities for families such as boosting stumps and shallow decision trees.
--
--   **Formalization Note.** The empirical Rademacher complexity is `EmpiricalRademacherComplexity` from `Definitions.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2`. The pattern set enters through any finite superset $P$ of $\pm1$ vectors, so no finiteness of $H$ is assumed.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 4, 'when H_k is a family of functions taking binary values, we can use an upper bound on the Rademacher complexity in terms of the growth function: R_m(H_k) <= sqrt(2 log Pi_{H_k}(m)/m)'; this is Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Theorem 3.7 (Massart's lemma) and Corollary 3.8, pp. 35-36

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass

open Finset in
theorem binary_class_rademacher_le_sqrt_log_patterns {Z : Type*} {m : ℕ} (hm : 0 < m) (H : Set (Z → ℝ)) (hH : H.Nonempty)
    (S : Fin m → Z) (P : Finset (Fin m → ℝ)) (hP : ∀ h ∈ H, (fun i => h (S i)) ∈ P)
    (hPpm : ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1) :
    EmpiricalRademacherComplexity H S ≤ Real.sqrt (2 * Real.log P.card / m) := by sorry

end FoundationsML.MultiClass
