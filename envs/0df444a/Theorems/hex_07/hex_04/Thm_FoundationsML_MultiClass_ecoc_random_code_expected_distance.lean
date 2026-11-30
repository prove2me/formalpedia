-- Prove2me | Theorems.hex_07.hex_04.Thm_FoundationsML_MultiClass_ecoc_random_code_expected_distance
-- name    : FoundationsML.MultiClass.ecoc_random_code_expected_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:01:20.275887+00:00
-- url     : https://prove2.me/theorems/0704cab3-463d-44e3-b046-d88c85f74fd9
-- title:
--   Random output codes: expected row distance $\mathbb E[\Delta]=\ell/2$
-- statement:
--   This computes the expected row distance of a random ECOC code. For two code rows $u,v$ of length $\ell$ with entries in $\{-1,0,+1\}$, the generalized Hamming distance is
--   $$
--   \Delta(u,v)=\sum_{s=1}^{\ell}\frac{1-u_sv_s}{2}.
--   $$
--
--   1. If the two rows are drawn independently and uniformly from $\{-1,+1\}^{\ell}$, then $\mathbb E[\Delta(u,v)]=\ell/2$.
--   2. If the two rows are drawn independently and uniformly from $\{-1,0,+1\}^{\ell}$, then $\mathbb E[\Delta(u,v)]=\ell/2$.
--
--   Each expectation is written as the average of $\Delta(u,v)$ over all $(2^\ell)^2$, respectively $(3^\ell)^2$, pairs of rows.
--
--   Hence, for a random code matrix, the ratio $\ell/\rho$ entering the ECOC training-error bound $\ell\,\bar\varepsilon/(\rho L(0))$ is, in expectation for each pair of rows, the constant $2$, independently of the number of classes.
--
--   **Formalization Note** A row in $\{-1,+1\}^\ell$ is encoded as `u : Fin ℓ → Fin 2` with entry $2u_s-1$, and a row in $\{-1,0,+1\}^\ell$ as `u : Fin ℓ → Fin 3` with entry $u_s-1$.
-- source:
--   Allwein, Schapire, Singer (2000), Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 4, after Eq. (6), p. 122 ("For a random matrix with components chosen uniformly over either {-1,+1} or {-1,0,+1}, the expected value of Delta(M(r1),M(r2)) for any distinct pair of rows is exactly ell/2"); ECOC framework of Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed.), Section 9.4.3

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_random_code_expected_distance (ℓ : ℕ) :
    (1 / ((2 : ℝ) ^ ℓ) ^ 2) * ∑ u : Fin ℓ → Fin 2, ∑ v : Fin ℓ → Fin 2,
        ∑ s, (1 - (2 * ((u s : ℕ) : ℝ) - 1) * (2 * ((v s : ℕ) : ℝ) - 1)) / 2 = (ℓ : ℝ) / 2 ∧
    (1 / ((3 : ℝ) ^ ℓ) ^ 2) * ∑ u : Fin ℓ → Fin 3, ∑ v : Fin ℓ → Fin 3,
        ∑ s, (1 - (((u s : ℕ) : ℝ) - 1) * (((v s : ℕ) : ℝ) - 1)) / 2 = (ℓ : ℝ) / 2 := by sorry

end FoundationsML.MultiClass
