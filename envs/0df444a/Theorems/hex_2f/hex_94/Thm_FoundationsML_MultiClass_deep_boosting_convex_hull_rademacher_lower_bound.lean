-- Prove2me | Theorems.hex_2f.hex_94.Thm_FoundationsML_MultiClass_deep_boosting_convex_hull_rademacher_lower_bound
-- name    : FoundationsML.MultiClass.deep_boosting_convex_hull_rademacher_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:31:39.029349+00:00
-- url     : https://prove2.me/theorems/2f948329-8824-520b-a950-2a0b90d6ff76
-- title:
--   $\widehat{\mathfrak R}_S(\mathrm{conv}\bigcup_kH_k)=\widehat{\mathfrak R}_S(\bigcup_kH_k)\ge\max_k\widehat{\mathfrak R}_S(H_k)\ge\sum_t\alpha_t\widehat{\mathfrak R}_S(H_{k_t})$ (DeepBoost, Eq. (1))
-- statement:
--   This is the comparison of complexity terms that Cortes, Mohri and Syed (*Deep Boosting*, ICML 2014, Section 2, Eq. (1)) and Kuznetsov, Mohri and Syed (*Multi-Class Deep Boosting*, NIPS 2014, Section 2) use to argue that their bounds are finer than a standard Rademacher complexity analysis of the convex hull.
--
--   **Setting.** Let $p>1$ and let $H_1,\dots,H_p$ be nonempty families of functions $Z\to[0,1]$. Let $S=(z_1,\dots,z_m)$ be a fixed sample, and let $\widehat{\mathfrak R}_S(G)=\mathbb E_\sigma\big[\sup_{g\in G}\frac1m\sum_{i=1}^m\sigma_ig(z_i)\big]$ denote the empirical Rademacher complexity, with $\sigma$ uniform on $\{\pm1\}^m$.
--
--   **Statement.**
--
--   1. The convex hull does not increase the complexity:
--   $$\widehat{\mathfrak R}_S\Big(\mathrm{conv}\bigcup_{k=1}^pH_k\Big)=\widehat{\mathfrak R}_S\Big(\bigcup_{k=1}^pH_k\Big).$$
--   2. For every $k$, $\widehat{\mathfrak R}_S(H_k)\le\widehat{\mathfrak R}_S(\bigcup_kH_k)$.
--   3. For every family index map $t\mapsto k_t$ on $\{1,\dots,T\}$ and all weights $\alpha_t\ge0$ with $\sum_t\alpha_t=1$,
--   $$\sum_{t=1}^T\alpha_t\,\widehat{\mathfrak R}_S(H_{k_t})\le\max_{1\le k\le p}\widehat{\mathfrak R}_S(H_k)\le\widehat{\mathfrak R}_S\Big(\mathrm{conv}\bigcup_{k=1}^pH_k\Big).$$
--
--   Hence the complexity term $\mathfrak R_m(\mathrm{conv}\bigcup_kH_k)$ of a standard margin bound for $F=\mathrm{conv}\bigcup_kH_k$ always dominates the mixture-weighted term $\sum_t\alpha_t\mathfrak R_m(H_{k_t})$ of the DeepBoost bounds. Taking expectations over $S\sim\mathcal D^m$ gives the paper's inequality (1) for $\mathfrak R_m$.
--
--   **Formalization Note.** The statement is for the empirical complexity at every fixed sample, with `EmpiricalRademacherComplexity` from `Definitions.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2`, so it implies the version for $\mathfrak R_m=\mathbb E_S\widehat{\mathfrak R}_S$. The convex hull is Mathlib's `convexHull ℝ` in the function space $Z\to\mathbb R$, and the maximum over $k$ is `Finset.sup'`.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 2, Eq. (1) and the preceding sentence 'since R_m(conv(U_k H_k)) = R_m(U_k H_k)'; restated for the multi-class setting in Kuznetsov, Mohri, Syed, Multi-Class Deep Boosting, NIPS 2014, Section 2, paragraph after Theorem 1

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass

open Finset in
theorem deep_boosting_convex_hull_rademacher_lower_bound {Z : Type*} {m p T : ℕ} (hp : 1 < p) (H : Fin p → Set (Z → ℝ))
    (hne : ∀ k, (H k).Nonempty) (hbd : ∀ k, ∀ h ∈ H k, ∀ z, 0 ≤ h z ∧ h z ≤ 1) (S : Fin m → Z) :
    EmpiricalRademacherComplexity (convexHull ℝ (⋃ k, H k)) S =
      EmpiricalRademacherComplexity (⋃ k, H k) S ∧
    (∀ k, EmpiricalRademacherComplexity (H k) S ≤ EmpiricalRademacherComplexity (⋃ k, H k) S) ∧
    (∀ (α : Fin T → ℝ) (kt : Fin T → Fin p), (∀ t, 0 ≤ α t) → ∑ t, α t = 1 →
      ∑ t, α t * EmpiricalRademacherComplexity (H (kt t)) S ≤
        univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun k => EmpiricalRademacherComplexity (H k) S) ∧
      univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun k => EmpiricalRademacherComplexity (H k) S) ≤
        EmpiricalRademacherComplexity (convexHull ℝ (⋃ k, H k)) S) := by sorry

end FoundationsML.MultiClass
