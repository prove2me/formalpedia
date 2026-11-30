-- Prove2me | Theorems.hex_1a.hex_68.Thm_FoundationsML_MultiClass_erc_abs_sub_le
-- name    : FoundationsML.MultiClass.erc_abs_sub_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:21:13.509283+00:00
-- url     : https://prove2.me/theorems/1a686f89-557c-5a34-8ba0-b19ce8049a0d
-- title:
--   $\widehat{\mathfrak R}_S(|F_1-F_2|)\le\widehat{\mathfrak R}_S(F_1)+\widehat{\mathfrak R}_S(F_2)$
-- statement:
--   The class of absolute differences of two bounded classes has empirical Rademacher complexity at most the sum of their complexities.
--
--   Let $F_1,F_2$ be nonempty families of functions $\mathcal X\to\mathbb R$ uniformly bounded by $M$, let $S=(x_1,\dots,x_m)$ be a sample, and write $|F_1-F_2|=\{x\mapsto|f_1(x)-f_2(x)|: f_1\in F_1,\ f_2\in F_2\}$. Then
--   $$
--   \widehat{\mathfrak R}_S(|F_1-F_2|)\le\widehat{\mathfrak R}_S(F_1)+\widehat{\mathfrak R}_S(F_2).
--   $$
--
--   This is inequality (9.9) in the proof of Lemma 9.1 (stated there after dividing by $2$): the last term of (9.8), $\frac1{2m}\mathbb E_\sigma\bigl[\sup_{h_1,h_2}\sum_i\sigma_i|(h_1-h_2)(x_i)|\bigr]$, is at most $\frac12\widehat{\mathfrak R}_S(F_1)+\frac12\widehat{\mathfrak R}_S(F_2)$. Together with $\max\{h_1,h_2\}=\frac12[h_1+h_2+|h_1-h_2|]$ and sub-additivity, it yields Lemma 9.1 for $l=2$.
--
--   **Formalization Note.** $\widehat{\mathfrak R}_S$ is the platform's `EmpiricalRademacherComplexity`, and $|F_1-F_2|$ is `Set.image2` of the pointwise absolute difference. Global boundedness is needed for Talagrand's lemma as stated on the platform.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 216 (PDF p. 233), proof of Lemma 9.1, eq. (9.9): 'Since x -> |x| is 1-Lipschitz, by Talagrand's lemma (lemma 5.7), the last term can be bounded ... = 1/2 R_S(F1) + 1/2 R_S(F2)'.

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass
theorem erc_abs_sub_le {X : Type*} {m : ℕ} (F1 F2 : Set (X → ℝ))
    (hF1 : F1.Nonempty) (hF2 : F2.Nonempty) (M : ℝ)
    (hb1 : ∀ f ∈ F1, ∀ x, |f x| ≤ M) (hb2 : ∀ g ∈ F2, ∀ x, |g x| ≤ M) (S : Fin m → X) :
    EmpiricalRademacherComplexity (Set.image2 (fun f g : X → ℝ => fun x => |f x - g x|) F1 F2) S
      ≤ EmpiricalRademacherComplexity F1 S + EmpiricalRademacherComplexity F2 S := by sorry

end FoundationsML.MultiClass
