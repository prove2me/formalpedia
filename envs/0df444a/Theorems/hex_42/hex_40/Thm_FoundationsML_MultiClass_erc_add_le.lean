-- Prove2me | Theorems.hex_42.hex_40.Thm_FoundationsML_MultiClass_erc_add_le
-- name    : FoundationsML.MultiClass.erc_add_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:07:15.511125+00:00
-- url     : https://prove2.me/theorems/42405097-3b56-43b2-a710-e4de50332bdd
-- title:
--   $\widehat{\mathfrak R}_S(F+G)\le\widehat{\mathfrak R}_S(F)+\widehat{\mathfrak R}_S(G)$
-- statement:
--   The empirical Rademacher complexity is sub-additive under pointwise sums of classes.
--
--   Let $Z$ be a set, $S=(z_1,\dots,z_m)\in Z^m$ a sample, and $F,G$ nonempty families of functions $Z\to\mathbb R$ that are bounded on the sample ($|f(z_i)|\le M$ and $|g(z_i)|\le M$ for all $f\in F$, $g\in G$ and $i$). Write $F+G=\{z\mapsto f(z)+g(z): f\in F,\ g\in G\}$. Then
--   $$
--   \widehat{\mathfrak R}_S(F+G)\le\widehat{\mathfrak R}_S(F)+\widehat{\mathfrak R}_S(G).
--   $$
--
--   This is the "sub-additivity of sup" step (9.8) in the proof of Lemma 9.1. There the class $\{\max\{h_1,h_2\}\}$ is written via $\max\{h_1,h_2\}=\frac12[h_1+h_2+|h_1-h_2|]$ and the supremum of a sum is split into a sum of suprema. The same step splits the class $\widetilde H$ into a true-label term and a max term in the proof of Theorem 9.2.
--
--   **Formalization Note.** $\widehat{\mathfrak R}_S$ is the platform's `EmpiricalRademacherComplexity`, an average of real `sSup`s over all $2^m$ sign vectors. The boundedness and nonemptiness hypotheses make these genuine suprema. $F+G$ is `Set.image2` of pointwise addition.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, p. 216 (PDF p. 233), proof of Lemma 9.1, eq. (9.8): 'using the sub-additivity of sup'; also p. 218, first display of the bound on R_m(H~) in the proof of Theorem 9.2.

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass
theorem erc_add_le {Z : Type*} {m : ℕ} (F G : Set (Z → ℝ)) (hF : F.Nonempty) (hG : G.Nonempty)
    (S : Fin m → Z) (M : ℝ) (hFb : ∀ f ∈ F, ∀ i, |f (S i)| ≤ M)
    (hGb : ∀ g ∈ G, ∀ i, |g (S i)| ≤ M) :
    EmpiricalRademacherComplexity (Set.image2 (fun f g : Z → ℝ => fun z => f z + g z) F G) S
      ≤ EmpiricalRademacherComplexity F S + EmpiricalRademacherComplexity G S := by sorry

end FoundationsML.MultiClass
