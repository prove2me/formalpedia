-- Prove2me | Theorems.hex_32.hex_c1.Thm_FoundationsML_MultiClass_empirical_rademacher_le_sqrt_pi_div_two_gaussian_bounded_class
-- name    : FoundationsML.MultiClass.empirical_rademacher_le_sqrt_pi_div_two_gaussian_bounded_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:15:21.317156+00:00
-- url     : https://prove2.me/theorems/32c17faf-ded9-59f5-9240-f29c53c1859b
-- title:
--   Gaussian multiplier inequality for bounded classes: $\widehat{\mathfrak R}_S(G)\le\sqrt{\pi/2}\,\widehat{\mathfrak G}_S(G)$ (Koltchinskii–Panchenko (2.6))
-- statement:
--   The second bound of Koltchinskii and Panchenko's Theorem 1 is stated with the Gaussian complexity $G_n(\mathcal F)$ instead of the Rademacher complexity. It rests on the Gaussian multiplier inequality $2E\|n^{-1}\sum\varepsilon_i\delta_{X_i}\|\le\sqrt{2\pi}\,E\|n^{-1}\sum g_i\delta_{X_i}\|$, their (2.6). This theorem is the corresponding comparison of empirical complexities for an arbitrary (possibly infinite) class that is bounded on the sample, with genuine suprema, as in the paper.
--
--   Let $S=(z_1,\dots,z_m)$ be a sample with $m\ge1$ and $G$ a nonempty family of functions $Z\to\mathbb R$ that is bounded on the sample: there is $B$ with $|f(z_i)|\le B$ for all $f\in G$ and all $i$. Let $\sigma_1,\dots,\sigma_m$ be independent uniform signs and $g_1,\dots,g_m$ independent standard Gaussians. Then
--   $$
--   \widehat{\mathfrak R}_S(G)=\mathbb E_\sigma\Big[\sup_{f\in G}\frac1m\sum_{i=1}^m\sigma_if(z_i)\Big]\ \le\ \sqrt{\frac\pi2}\;\mathbb E_g\Big[\sup_{f\in G}\frac1m\sum_{i=1}^mg_if(z_i)\Big]=\sqrt{\frac\pi2}\,\widehat{\mathfrak G}_S(G).
--   $$
--
--   The constant $\sqrt{\pi/2}=1/\mathbb E|g_1|$ comes from writing a Gaussian as an independent sign times its absolute value. The bound lets every Rademacher-complexity estimate in the paper (in particular the margin bounds of Section 5) be replaced by a Gaussian-complexity estimate, which is what the Gaussian comparison arguments of Section 6 produce.
--
--   **Formalization Note** The Rademacher side is `FoundationsML.MultiClass.EmpiricalRademacherComplexity` of $G$ (a finite average over the $2^m$ sign vectors of the real supremum over $G$). The Gaussian side is the Bochner integral of $v\mapsto\sup_{f\in G}\frac1m\sum_iv_if(z_i)$ (written `⨆ f : G`) against $\prod_{i<m}\mathcal N(0,1)$. The boundedness hypothesis makes this supremum finite, Lipschitz in $v$ and integrable. The finite-class version is the platform theorem `empirical_rademacher_le_sqrt_pi_div_two_gaussian`.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Theorem 1 (second bound), p. 7, inequality (2.6): 2E||n^{-1} sum eps_i delta_{X_i}|| <= sqrt(2 pi) E||n^{-1} sum g_i delta_{X_i}||; empirical version for classes bounded on the sample, genuine suprema, constant sqrt(pi/2) = 1/E|g|

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real FoundationsML.MultiClass
theorem empirical_rademacher_le_sqrt_pi_div_two_gaussian_bounded_class {Z : Type*} (m : ℕ) (hm : 0 < m) (S : Fin m → Z) (G : Set (Z → ℝ))
    (hG : G.Nonempty) (hb : ∃ B : ℝ, ∀ f ∈ G, ∀ i, |f (S i)| ≤ B) :
    EmpiricalRademacherComplexity G S ≤
      Real.sqrt (π / 2) * ∫ g : Fin m → ℝ,
        (⨆ f : G, (1 / (m : ℝ)) * ∑ i, g i * (f : Z → ℝ) (S i))
          ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
