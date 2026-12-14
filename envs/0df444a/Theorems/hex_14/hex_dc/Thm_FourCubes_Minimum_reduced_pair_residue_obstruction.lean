-- Prove2me | Theorems.hex_14.hex_dc.Thm_FourCubes_Minimum_reduced_pair_residue_obstruction
-- name    : FourCubes.Minimum.reduced_pair_residue_obstruction
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:35:38.878066+00:00
-- url     : https://prove2.me/theorems/14dc0c41-9ea5-54db-9861-a63b08e2af1e
-- title:
--   Distinct selected factors force all four coordinates to vanish after reduction
-- statement:
--   Let a ring map R→S have integral-domain codomain and send p to zero. Suppose p divides a,c, the two selected pair factors x+ηy=ga and z+θw=gc hold, and c divides the product of the two other left factors while a divides the two other right factors. If the selected coefficients remain distinct from their respective other coefficients after reduction, all four reduced coordinates vanish.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumArithmetic.lean#L147-L173

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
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
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic

set_option autoImplicit false

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum
























/-- If a common divisor of the reduced pair values maps to zero in a
residue domain where the linear roots remain distinct, every coordinate
of the original quadruple maps to zero. -/
theorem reduced_pair_residue_obstruction {R S : Type*}
    [CommRing R] [CommRing S] [IsDomain S] (reduce : R →+* S)
    {p g a c x y z w η η₁ η₂ θ θ₁ θ₂ : R}
    (hp : reduce p = 0) (ha : p ∣ a) (hc : p ∣ c)
    (hleft : x + η*y = g*a) (hright : z + θ*w = g*c)
    (hleftRest : c ∣ (x+η₁*y)*(x+η₂*y))
    (hrightRest : a ∣ (z+θ₁*w)*(z+θ₂*w))
    (hη₁ : reduce η ≠ reduce η₁) (hη₂ : reduce η ≠ reduce η₂)
    (hθ₁ : reduce θ ≠ reduce θ₁) (hθ₂ : reduce θ ≠ reduce θ₂) :
    reduce x = 0 ∧ reduce y = 0 ∧ reduce z = 0 ∧ reduce w = 0 := by sorry







































































end FourCubes.Minimum
