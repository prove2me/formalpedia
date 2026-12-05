-- Prove2me | Theorems.hex_01.hex_ef.Thm_WeilConjectures_Etale_isLocalization_away_and_isEtaleAt_integralClosure
-- name    : WeilConjectures.Etale.isLocalization_away_and_isEtaleAt_integralClosure
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:36.363351+00:00
-- url     : https://prove2.me/theorems/01efe79e-060c-52ac-baa9-8bf491cf45cd
-- title:
--   An integral formally étale algebra over $R[1/f]$ extends its integral closure
-- statement:
--   Let $f\in R$ and $D$ integral and formally étale over $R[1/f]$. Then $D$ is the localization at $f$ of the integral closure $B$ of $R$ in $D$, and $B$ is étale over $R$ at every prime not containing $f$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, Arcata, Chapter V, Lemma 2.3.2 (special case of Abhyankar's lemma) and its proof, pp. 60–61 (PDF pp. 65–66). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false

theorem WeilConjectures.Etale.isLocalization_away_and_isEtaleAt_integralClosure
    {R Rf D : Type*} [CommRing R] [CommRing Rf] [CommRing D] (f : R)
    [Algebra R Rf] [IsLocalization.Away f Rf] [Algebra R D] [Algebra Rf D] [IsScalarTower R Rf D]
    [Algebra.IsIntegral Rf D] [Algebra.FormallyEtale Rf D] :
    IsLocalization.Away (algebraMap R (integralClosure R D) f) D ∧
      ∀ (Q : Ideal (integralClosure R D)) [Q.IsPrime],
        algebraMap R (integralClosure R D) f ∉ Q → Algebra.IsEtaleAt R Q := by sorry
