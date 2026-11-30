-- Prove2me | Theorems.hex_0d.hex_29.Thm_FoundationsML_MultiClass_softmax_convex_max_approximation
-- name    : FoundationsML.MultiClass.softmax_convex_max_approximation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:08:27.459052+00:00
-- url     : https://prove2.me/theorems/0d297fe5-1b81-5635-8722-44b4e7dfde97
-- title:
--   Soft-max $\log\sum_j e^{x_j}$ is convex and within $\log k$ of the max
-- statement:
--   This formalizes the properties of the soft-max function used in Section 9.5 to compare CRFs (9.24) with M3N (9.22).
--
--   For $k\ge1$ let $f:\mathbb R^k\to\mathbb R$ be the soft-max (log-sum-exp) function
--   $$
--   f(x_1,\dots,x_k)=\log\Big(\sum_{j=1}^k e^{x_j}\Big).
--   $$
--   Then
--
--   1. $f$ is convex on $\mathbb R^k$;
--   2. $f$ approximates the maximum within $\log k$: for every $x\in\mathbb R^k$,
--   $$
--   \max_{j}x_j\;\le\;f(x)\;\le\;\max_j x_j+\log k .
--   $$
--
--   These two facts are what the book means by "$f$ is a convex function known as the soft-max, since it provides a smooth approximation of $(x_1,\dots,x_k)\mapsto\max(x_1,\dots,x_k)$". In particular, replacing the max in (9.22) by $f$ yields the CRF objective (9.24) up to an additive error of at most $C\,m\log|\mathcal Y|$.
--
--   **Formalization Note** The maximum is `Finset.sup'` over `Fin k`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.5 (Structured prediction algorithms), discussion after (9.24), p. 235

import Mathlib

namespace FoundationsML.MultiClass

theorem softmax_convex_max_approximation {k : ℕ} (hk : 0 < k) :
    ConvexOn ℝ Set.univ (fun x : Fin k → ℝ => Real.log (∑ j, Real.exp (x j))) ∧
    ∀ x : Fin k → ℝ,
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) x ≤ Real.log (∑ j, Real.exp (x j)) ∧
      Real.log (∑ j, Real.exp (x j)) ≤
        Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) x + Real.log k := by sorry

end FoundationsML.MultiClass
