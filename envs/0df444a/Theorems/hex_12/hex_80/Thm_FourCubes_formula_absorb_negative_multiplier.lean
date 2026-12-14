-- Prove2me | Theorems.hex_12.hex_80.Thm_FourCubes_formula_absorb_negative_multiplier
-- name    : FourCubes.formula_absorb_negative_multiplier
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:18:56.399352+00:00
-- url     : https://prove2.me/theorems/128074ac-a969-51ac-af03-c9e063b7f882
-- title:
--   A simultaneous sign change preserves the four-cube map
-- statement:
--   For any integer parameter tuple p, replacing its entries u,v,n,t,k by their negatives while keeping all other entries unchanged leaves the polynomial map formula(p) unchanged.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/Coverage.lean#L149-L165

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Theorems.hex_ab.hex_b1.Thm_FourCubes_formula_of_zero_D

set_option autoImplicit false

namespace FourCubes
namespace Quadruple













end Quadruple

namespace Recovery









end Recovery



/-- The sign of the multiplier can be absorbed into the four inputs that enter R linearly. -/
theorem formula_absorb_negative_multiplier (p : Parameters ℤ) :
    formula {p with u := -p.u, v := -p.v, n := -p.n, t := -p.t, k := -p.k} = formula p := by sorry







end FourCubes
