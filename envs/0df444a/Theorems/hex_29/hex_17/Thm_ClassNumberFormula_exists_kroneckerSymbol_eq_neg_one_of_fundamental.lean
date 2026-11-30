-- Prove2me | Theorems.hex_29.hex_17.Thm_ClassNumberFormula_exists_kroneckerSymbol_eq_neg_one_of_fundamental
-- name    : ClassNumberFormula.exists_kroneckerSymbol_eq_neg_one_of_fundamental
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:46:37.720047+00:00
-- url     : https://prove2.me/theorems/291778cc-faeb-5df0-9024-9982a86d560e
-- title:
--   Fundamental discriminants of absolute value $>2$ give Kronecker value $-1$
-- statement:
--   Let $d$ be a fundamental discriminant with $|d|>2$, and let $\chi$ be a Dirichlet character modulo $|d|$ agreeing with the Kronecker symbol $\bigl(\frac{d}{\cdot}\bigr)$. Then there exists $n$ with
--
--   $$
--   \chi(n)=-1.
--   $$
--
--   Fundamental discriminants of absolute value greater than $1$ give nonprincipal real characters (conductor $|d|$), hence a unit residue class where the value is $-1$. The hypothesis $|d|>2$ matches Hermite–Minkowski for quadratic fields. The unstrengthened statement without `IsFundamentalDiscriminant` is false (counterexample $d=4$).
--
--   **Formalization Note** This is the corrected packaging for use under `discr K` of a quadratic number field.
-- source:
--   Mission 'Class Number Formula' (cc969585); Davenport GTM74 Ch.6; Wikipedia Class number formula; hexagon:2611.01108v1; counterex d=4 for unstrengthened form

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula

theorem exists_kroneckerSymbol_eq_neg_one_of_fundamental (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    ∃ n : ℕ, χ n = -1 := by sorry

end ClassNumberFormula
