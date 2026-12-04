-- Prove2me | Theorems.hex_21.hex_4a.Thm_ClassNumberFormula_exists_algEquiv_adjoinRoot_of_discr_eq
-- name    : ClassNumberFormula.exists_algEquiv_adjoinRoot_of_discr_eq
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:14.534077+00:00
-- url     : https://prove2.me/theorems/214ae839-222b-51ef-901a-2ba8c52e99a2
-- title:
--   A quadratic field is determined by its discriminant
-- statement:
--   A number field $K$ of degree $2$ whose discriminant is
--   $\mathrm{quadDisc}\, m$ (for a squarefree kernel $m$) is isomorphic to the model
--   $\mathbb{Q}(\sqrt{m})$: the discriminant determines a quadratic field up to
--   isomorphism, since $K = \mathbb{Q}(\sqrt{m'})$ for its own kernel $m'$ and
--   $\operatorname{disc} K = \mathrm{quadDisc}\, m'$ forces $m' = m$.
--
--   Together with the invariance of the class number under isomorphism, this reduces
--   the forms–classes bridge for an arbitrary quadratic field to the bridge for the
--   concrete model.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem exists_algEquiv_adjoinRoot_of_discr_eq (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hdK : discr K = quadDisc m) :
    Nonempty (K ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := by sorry

end ClassNumberFormula
