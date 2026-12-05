-- Prove2me | Theorems.hex_28.hex_da.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_of_formallyEtale_localization
-- name    : WeilConjectures.Etale.isEtaleAt_integralClosure_of_formallyEtale_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:24.233547+00:00
-- url     : https://prove2.me/theorems/28da935d-f486-5f35-b761-53dec001fe1e
-- title:
--   Étaleness of an integral closure from its localization
-- statement:
--   Let $R\to Y$, $M\subseteq R$ multiplicative, $R_M=M^{-1}R$, $Y_M=M^{-1}Y$. If the integral closure of $R_M$ in $Y_M$ is formally étale over $R_M$, then the integral closure of $R$ in $Y$ is étale over $R$ at every prime disjoint from the image of $M$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.3 (tag 00U2), p. 382. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

theorem WeilConjectures.Etale.isEtaleAt_integralClosure_of_formallyEtale_localization {R Y Rₘ Yₘ : Type} [CommRing R]
    [CommRing Y] [Algebra R Y] (M : Submonoid R) [CommRing Rₘ] [CommRing Yₘ] [Algebra R Rₘ]
    [IsLocalization M Rₘ] [Algebra Y Yₘ] [Algebra R Yₘ] [Algebra Rₘ Yₘ] [IsScalarTower R Y Yₘ]
    [IsScalarTower R Rₘ Yₘ] [IsLocalization (Algebra.algebraMapSubmonoid Y M) Yₘ]
    (het : Algebra.FormallyEtale Rₘ (integralClosure Rₘ Yₘ))
    (Q : Ideal (integralClosure R Y)) [Q.IsPrime]
    (hQ : Disjoint (Q : Set (integralClosure R Y))
      (Algebra.algebraMapSubmonoid (integralClosure R Y) M)) :
    Algebra.IsEtaleAt R Q := by sorry
