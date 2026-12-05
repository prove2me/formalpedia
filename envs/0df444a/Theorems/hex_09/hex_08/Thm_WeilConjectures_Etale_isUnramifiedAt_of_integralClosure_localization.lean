-- Prove2me | Theorems.hex_09.hex_08.Thm_WeilConjectures_Etale_isUnramifiedAt_of_integralClosure_localization
-- name    : WeilConjectures.Etale.isUnramifiedAt_of_integralClosure_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:48.754287+00:00
-- url     : https://prove2.me/theorems/09083608-14d5-51d7-8c00-7e2ddc2ff989
-- title:
--   Unramifiedness of an integral closure can be checked after localization
-- statement:
--   Let $R\to D$, $M\subseteq R$ multiplicative, $O=M^{-1}R$ and $P=M^{-1}D$, and $Q$ a prime of the integral closure of $R$ in $D$ avoiding $M$. If the integral closure of $O$ in $P$ is unramified over $O$ at every prime contracting to $Q$, then the integral closure of $R$ in $D$ is unramified over $R$ at $Q$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 36.11 (tag 0307): integral closure commutes with localization, p. 77. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.7 (tag 02FM), p. 406. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ad.hex_3e.Def_WeilConjectures_Etale_IsUnramifiedAtOfIntegralClosureLocalizationDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false

theorem WeilConjectures.Etale.isUnramifiedAt_of_integralClosure_localization
    {R D O P : Type*} [CommRing R] [CommRing D] [CommRing O] [CommRing P] [Algebra R D]
    (M : Submonoid R) [Algebra R O] [IsLocalization M O]
    [Algebra D P] [Algebra O P] [Algebra R P] [IsScalarTower R D P] [IsScalarTower R O P]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) P]
    (Q : Ideal (integralClosure R D)) [Q.IsPrime]
    (hQ : ∀ m ∈ M, algebraMap R (integralClosure R D) m ∉ Q)
    (h : ∀ (Q' : Ideal (integralClosure O P)) [Q'.IsPrime],
      Q'.comap (integralClosureLocalizationMap R D O P) = Q → Algebra.IsUnramifiedAt O Q') :
    Algebra.IsUnramifiedAt R Q := by sorry
