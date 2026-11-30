-- Prove2me | Theorems.hex_27.hex_96.Thm_ClassNumberFormula_BinaryQuadForm_comp_mul
-- name    : ClassNumberFormula.BinaryQuadForm.comp_mul
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:13.085405+00:00
-- url     : https://prove2.me/theorems/2796357a-3d6c-59eb-8d0b-816104582d9c
-- title:
--   Substitution of forms is a right action of $SL_2(\mathbb{Z})$
-- statement:
--   Substituting first by $\gamma$ and then by $\delta$ is the same as
--   substituting by the product $\gamma\delta$: the substitution operation `comp`
--   is a right action of $SL_2(\mathbb{Z})$ on binary quadratic forms. Together with
--   the identity law this gives symmetry and transitivity of proper equivalence.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.comp_mul (f : BinaryQuadForm)
    (γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : (f.comp γ).comp δ = f.comp (γ * δ) := by sorry

end ClassNumberFormula
