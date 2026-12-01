-- Prove2me | Theorems.hex_03.hex_73.Thm_ClassNumberFormula_BinaryQuadForm_properlyEquivalent_equivalence
-- name    : ClassNumberFormula.BinaryQuadForm.properlyEquivalent_equivalence
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:51:10.574053+00:00
-- url     : https://prove2.me/theorems/0373c0f3-2965-5284-b753-fe57bb6fec9f
-- title:
--   Proper equivalence of binary quadratic forms is an equivalence relation
-- statement:
--   Proper equivalence of integral binary quadratic forms — being carried to
--   one another by a determinant-$1$ substitution — is an equivalence relation:
--   reflexivity is the identity substitution, symmetry uses the inverse matrix, and
--   transitivity uses the product of matrices. This is the relation whose classes
--   the form class number counts.
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.properlyEquivalent_equivalence :
    Equivalence BinaryQuadForm.ProperlyEquivalent := by sorry

end ClassNumberFormula
