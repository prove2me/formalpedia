-- Prove2me | Theorems.hex_35.hex_38.Thm_ClassNumberFormula_exists_quadratic_field_discr_eq_of_fundamental
-- name    : ClassNumberFormula.exists_quadratic_field_discr_eq_of_fundamental
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-29T21:17:46.292696+00:00
-- url     : https://prove2.me/theorems/3538132f-d987-46a4-aee4-da4ece76aca9
-- title:
--   A quadratic field of discriminant $d$ exists for every fundamental discriminant $d$
-- statement:
--   Let $d$ be a fundamental discriminant. Then there exists a quadratic number field
--   $K$ whose discriminant is exactly $d$: one can take $K = \mathbb{Q}(\sqrt{m})$, where
--   $m$ is the squarefree kernel of $d$ (that is, $m = d$ when $d \equiv 1 \pmod 4$, and
--   $m = m_0$ when $d = 4m_0$ with $m_0 \equiv 2, 3 \pmod 4$). The field has
--   $[K : \mathbb{Q}] = 2$; it has two real places and no complex places when $d > 0$,
--   and no real places and one complex place when $d < 0$.
--
--   This is the *realisation* (existence) direction for quadratic discriminants: the
--   converse — that the discriminant of every quadratic number field is a fundamental
--   discriminant — is already on the platform as
--   `ClassNumberFormula.discr_is_fundamental_of_finrank_two`. Together they say the
--   fundamental discriminants are exactly the discriminants of quadratic fields.
--   This theorem is the field-existence input needed by Dirichlet's class number
--   formula for forms (the mission capstones
--   `dirichlet_class_number_formula_pos` and `dirichlet_class_number_formula_neg`),
--   whose statements quantify over $d$ alone and must therefore instantiate a field
--   with $\operatorname{disc} K = d$.
-- source:
--   Standard algebraic number theory: the discriminant of Q(sqrt(m)) for squarefree m is m if m = 1 (mod 4) and 4m otherwise; see e.g. Davenport, Multiplicative Number Theory, or Narkiewicz, Elementary and Analytic Theory of Algebraic Numbers, Ch. 2. Converse on the platform: ClassNumberFormula.discr_is_fundamental_of_finrank_two (5134aaa0).

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem exists_quadratic_field_discr_eq_of_fundamental (d : ℤ)
    (hd : IsFundamentalDiscriminant d) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ discr K = d ∧
      (0 < d → nrRealPlaces K = 2 ∧ nrComplexPlaces K = 0) ∧
      (d < 0 → nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1) := by sorry

end ClassNumberFormula
