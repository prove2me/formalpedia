-- Prove2me | Theorems.hex_40.hex_f7.Thm_FoundationsML_MultiClass_empirical_rademacher_constant_shift_bound
-- name    : FoundationsML.MultiClass.empirical_rademacher_constant_shift_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:20.790661+00:00
-- url     : https://prove2.me/theorems/40f7d8bd-3835-5ac0-bf4f-b3bc00a71231
-- title:
--   Shifting a class by constants $y\in[-M,M]$ costs at most $M/\sqrt m$ in empirical Rademacher complexity (Koltchinskii–Panchenko (4.3))
-- statement:
--   In the proof of their Theorem 10, Koltchinskii and Panchenko bound the Rademacher complexity of the class $\{\varphi((f-y)/\delta)-1:\ f\in\mathcal F,\ y\in[-M,M]\}$. Besides the Lipschitz contraction, this requires controlling the shifts $f\mapsto f-y$, which costs an additive term $Mn^{-1/2}$ in bound (4.3). This theorem isolates that cost for the empirical Rademacher complexity.
--
--   Let $S=(z_1,\dots,z_m)$ be a sample with $m\ge1$. Let $G$ be a nonempty family of functions $Z\to\mathbb R$, uniformly bounded by some $B$. For $M\ge0$ consider the shifted family
--   $$
--   G-[-M,M]=\{\,z\mapsto g(z)-y:\ g\in G,\ y\in[-M,M]\,\}.
--   $$
--   Then
--   $$
--   \widehat{\mathfrak R}_S\big(G-[-M,M]\big)\ \le\ \widehat{\mathfrak R}_S(G)+\frac{M}{\sqrt m},
--   $$
--   where $\widehat{\mathfrak R}_S(G)=\mathbb E_\sigma\big[\sup_{g\in G}\frac1m\sum_{i=1}^m\sigma_ig(z_i)\big]$ is the empirical Rademacher complexity with independent uniform signs $\sigma_i\in\{\pm1\}$.
--
--   The bound $M/\sqrt m$ comes from $\mathbb E_\sigma\big|\sum_i\sigma_i\big|\le\sqrt m$.
--
--   **Formalization Note** The empirical Rademacher complexity is `FoundationsML.MultiClass.EmpiricalRademacherComplexity` (the exact uniform average over the $2^m$ sign vectors, with `sSup` over the family). The uniform bound $B$ ensures that the suprema are finite.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 4, proof of Theorem 10, p. 18, bound (4.3): the class tilde G_delta = {phi((f - y)/delta) - 1 : f in F, y in [-M, M]} has Rademacher term (4/delta)[E||n^{-1} sum eps_i delta_{X_i}||_F + M n^{-1/2}]; the M n^{-1/2} term is the cost of the shifts y in [-M, M]. Rademacher complexity as in Mohri-Rostamizadeh-Talwalkar, Foundations of Machine Learning 2nd ed., Definition 3.1

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass
theorem empirical_rademacher_constant_shift_bound {Z : Type*} (m : ℕ) (hm : 0 < m) (S : Fin m → Z) (G : Set (Z → ℝ))
    (hG : G.Nonempty) (B : ℝ) (hB : ∀ g ∈ G, ∀ z, |g z| ≤ B) (M : ℝ) (hM : 0 ≤ M) :
    EmpiricalRademacherComplexity
        {h : Z → ℝ | ∃ g ∈ G, ∃ y ∈ Set.Icc (-M) M, h = fun z => g z - y} S ≤
      EmpiricalRademacherComplexity G S + M / Real.sqrt m := by sorry

end FoundationsML.MultiClass
