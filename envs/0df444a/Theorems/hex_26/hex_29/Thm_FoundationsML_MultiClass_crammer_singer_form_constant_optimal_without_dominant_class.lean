-- Prove2me | Theorems.hex_26.hex_29.Thm_FoundationsML_MultiClass_crammer_singer_form_constant_optimal_without_dominant_class
-- name    : FoundationsML.MultiClass.crammer_singer_form_constant_optimal_without_dominant_class
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:08.721551+00:00
-- url     : https://prove2.me/theorems/26291ffb-ce3d-55ca-bc21-3366ae458519
-- title:
--   Crammer–Singer form $\varphi(f_c-\max_{k\ne c}f_k)$: if all $q_c\le1/2$, $f=0$ is optimal so ISC fails (Zhang §4.1)
-- statement:
--   This makes precise a claim of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.1) about the Crammer–Singer formulation, Eq. (11):
--   $$
--   \Psi_c(f)=\varphi\Big(f_c-\max_{k\ne c}f_k\Big).
--   $$
--   Zhang writes that "for convex $\varphi$, this method is usually not infinite-sample consistent", and that "unless $q_1>0.5$, we can choose $f_1=f_2$ to achieve the optimal value". This theorem proves that statement for every convex non-increasing $\varphi$.
--
--   **Setting.** Let $K\ge2$ and let $\varphi:\mathbb R\to\mathbb R$ be convex and non-increasing. Let $q\in\Lambda_K$ be a probability vector ($q_c\ge0$, $\sum_cq_c=1$) with no dominant class:
--   $$
--   q_c\le\tfrac12\qquad\text{for every }c.
--   $$
--   The conditional risk of (11) is
--   $$
--   W(q,f)=\sum_{c=1}^Kq_c\,\varphi\Big(f_c-\max_{k\ne c}f_k\Big).
--   $$
--
--   **Statement.**
--
--   1. $W(q,f)\ge\varphi(0)$ for every $f\in\mathbb R^K$.
--   2. $W(q,0)=\varphi(0)$, so the constant score vector is optimal.
--   3. Consequently, for every label $c$ there is an optimal $f$ with $f_c=\max_kf_k$.
--
--   So when no class has conditional probability above $\tfrac12$, the minimal surrogate risk is attained by a score vector that does not distinguish the classes. The ISC condition $\inf\{W(q,f):f_c=\max_kf_k\}>W^\ast(q)$ therefore fails for every label $c$ that is not most likely, and the Crammer–Singer method with any convex non-increasing loss (for instance the hinge loss) is not infinite-sample consistent. When $\max_kq_k>\tfrac12$, Zhang notes that the method is well behaved.
--
--   **Formalization Note.** $\max_{k\ne c}f_k$ is `Finset.sup'` over `univ.erase c`, which is nonempty because $K\ge2$. Zhang's displayed formula for the restricted family $f_1\ge f_2=\dots=f_K$ reads $W=q_1\varphi(f_1-f_2)-\sum_{k\ge2}q_k\varphi(f_2-f_1)$. The minus sign is a typo: the correct value is $q_1\varphi(f_1-f_2)+(1-q_1)\varphi(f_2-f_1)$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.1, Eq. (11) and the following paragraph ('for convex phi, this method is usually not ISC ... unless q1 > 0.5, we can choose f1 = f2 to achieve the optimal value'; displayed W has a sign typo)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem crammer_singer_form_constant_optimal_without_dominant_class {K : ℕ} (hK : 2 ≤ K) (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ)
    (hanti : Antitone φ) (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1)
    (hhalf : ∀ c, q c ≤ 1 / 2) :
    let M : (Fin K → ℝ) → Fin K → ℝ := fun f c =>
      (univ.erase c).sup' ((erase_nonempty (mem_univ c)).2
        (univ_nontrivial_iff.2 (Fin.nontrivial_iff_two_le.2 hK))) f
    let W : (Fin K → ℝ) → ℝ := fun f => ∑ c, q c * φ (f c - M f c)
    (∀ f, φ 0 ≤ W f) ∧ W 0 = φ 0 ∧
    (∀ c : Fin K, ∃ f : Fin K → ℝ, (∀ k, f k ≤ f c) ∧ ∀ g, W f ≤ W g) := by sorry

end FoundationsML.MultiClass
