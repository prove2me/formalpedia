-- Prove2me | Theorems.hex_35.hex_7c.Thm_WeilConjectures_Etale_exists_eq_of_isIntegral_localization_of_normal
-- name    : WeilConjectures.Etale.exists_eq_of_isIntegral_localization_of_normal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:42:07.522844+00:00
-- url     : https://prove2.me/theorems/357c0735-faea-5dc9-b45d-411657659ab8
-- title:
--   A ring with normal local rings is integrally closed in its localizations at nonzerodivisors
-- statement:
--   Let $T$ have localizations at maximal ideals integrally closed domains, $S\subseteq T$ consisting of nonzerodivisors and $T_S=S^{-1}T$. Every element of $T_S$ integral over $T$ comes from $T$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 37.12 (tag 034M), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

theorem WeilConjectures.Etale.exists_eq_of_isIntegral_localization_of_normal {T Ty : Type} [CommRing T] [CommRing Ty]
    [Algebra T Ty] (S : Submonoid T) [IsLocalization S Ty] (hS : S ≤ nonZeroDivisors T)
    (hnorm : ∀ (P : Ideal T) [P.IsMaximal],
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P))
    (x : Ty) (hx : IsIntegral T x) : ∃ t : T, algebraMap T Ty t = x := by sorry
