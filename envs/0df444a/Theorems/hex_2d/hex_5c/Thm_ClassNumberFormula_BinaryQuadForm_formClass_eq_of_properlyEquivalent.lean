-- Prove2me | Theorems.hex_2d.hex_5c.Thm_ClassNumberFormula_BinaryQuadForm_formClass_eq_of_properlyEquivalent
-- name    : ClassNumberFormula.BinaryQuadForm.formClass_eq_of_properlyEquivalent
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T14:53:34.50806+00:00
-- url     : https://prove2.me/theorems/2d5c8935-b6b5-5564-bdad-5f78ebd59724
-- title:
--   Properly equivalent forms have the same ideal class (negative discriminant)
-- statement:
--   For d < 0 fundamental (in the form quadDisc m for squarefree m), properly equivalent forms of discriminant d have attached ideals in the same ideal class of the model field ℚ(√m): the class of I(g) equals the class of I(f). The nonvanishing of the attached ideals is taken as a hypothesis (it is formIdeal_ne_zero in the tree).
-- source:
--   Gauss correspondence between binary quadratic forms and ideal classes of quadratic fields; see e.g. Cox, Primes of the Form x^2 + ny^2, Ch. 2-3, or Davenport, Multiplicative Number Theory, Ch. 6. Part of the Gap B (forms = classes) tree for Dirichlet's class number formula.

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula

theorem BinaryQuadForm.formClass_eq_of_properlyEquivalent (d : ℤ) (hd : d < 0)
    (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hdisc : quadDisc m = d)
    (f g : BinaryQuadForm) (hf : f.disc = d) (hg : g.disc = d)
    (hf0 : f.a ≠ 0) (hg0 : g.a ≠ 0)
    (hfnz : f.formIdeal m (hdisc ▸ hf) ≠ 0) (hgnz : g.formIdeal m (hdisc ▸ hg) ≠ 0)
    (h : BinaryQuadForm.ProperlyEquivalent f g) :
    ClassGroup.mk0 ⟨g.formIdeal m (hdisc ▸ hg), mem_nonZeroDivisors_iff_ne_zero.mpr hgnz⟩ =
      ClassGroup.mk0 ⟨f.formIdeal m (hdisc ▸ hf), mem_nonZeroDivisors_iff_ne_zero.mpr hfnz⟩ := by sorry

end ClassNumberFormula
