-- Prove2me | Theorems.hex_33.hex_08.Thm_LefebvreVariations_ramanujan_cosine_series_modulus_four
-- name    : LefebvreVariations.ramanujan_cosine_series_modulus_four
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:49:31.8708+00:00
-- url     : https://prove2.me/theorems/3308b2b0-1ec8-47f0-86dc-0c1ab6f751b8
-- title:
--   Lefebvre's variations, No. 340 — on a theme by Ramanujan: a cosine Dirichlet series with quadratic phase of modulus 4 equals a finite trigonometric sum
-- statement:
--   The absolutely convergent series
--   $$
--   \sum_{n=1}^{\infty}\frac{\cos(\pi n^{2}/4)}{n^{2}}
--   =\frac{\pi^{2}}{6}-\frac{\pi^{2}}{\sqrt{4}}\sum_{r=1}^{4}\frac{r}{4}\Bigl(1-\frac{r}{4}\Bigr)\sin\Bigl(\frac{\pi}{4}+\frac{\pi r^{2}}{4}\Bigr).
--   $$
--
--   This is the case $a=4$ of an evaluation found on page 196 of Ramanujan's lost notebook, which is asserted for every even positive integer $a$ (for $a=2$ it reduces to Euler's evaluation of $\sum 1/n^2$). The left side is a Dirichlet series with a quadratic phase, the right side a finite trigonometric sum.
--
--   **Formalization Note** The series is given by `HasSum` over `n : ℕ` with the shift `n + 1`; the finite sum runs over `Finset.Icc (1 : ℕ) 4` and all quotients are taken in the reals.
--
--   **Why this is a variation.** Variation on RamanujanLostNotebook.PartIV.entry_10_3_1_a (Open on the platform; proved by Berndt-Chan-Tanigawa in the literature), Ramanujan's evaluation of sum cos(pi n^2/a)/n^2 for every even positive integer a. Here a is fixed to 4, a parameter case of the parent, which stays open for other even a. Truth rests on my 60-digit check via Hurwitz zeta of the exact identity; the parent has the same shape.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   B. C. Berndt, H. H. Chan and Y. Tanigawa, Two Dirichlet series evaluations found on page 196 of Ramanujan's Lost Notebook, Math. Proc. Cambridge Philos. Soc. (2012), DOI 10.1017/S0305004112000151 (existence and subject confirmed from the journal page; the theorems were not read). Also G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part IV, Springer 2013, Chapter 10 (not read, cited from memory). Truth established independently: the series is periodic in n mod 4 in its phase, so it equals sum_r cos(pi r^2/4) 4^-2 zeta(2, r/4) (Hurwitz zeta); mpmath at 60 digits matches the stated closed form to 1e-60 for a = 4 (also a = 2, 8).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem ramanujan_cosine_series_modulus_four :
    HasSum (fun n : ℕ => Real.cos (Real.pi * ((n : ℝ) + 1) ^ 2 / 4) / ((n : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 / 6
        - Real.pi ^ 2 / Real.sqrt 4
          * ∑ r ∈ Finset.Icc (1 : ℕ) 4,
              (r : ℝ) / 4 * (1 - (r : ℝ) / 4)
                * Real.sin (Real.pi / 4 + Real.pi * (r : ℝ) ^ 2 / 4)) := by
  sorry

end LefebvreVariations
