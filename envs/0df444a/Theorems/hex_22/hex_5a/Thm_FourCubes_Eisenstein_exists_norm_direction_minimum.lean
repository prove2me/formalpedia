-- Prove2me | Theorems.hex_22.hex_5a.Thm_FourCubes_Eisenstein_exists_norm_direction_minimum
-- name    : FourCubes.Eisenstein.exists_norm_direction_minimum
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:16:47.460031+00:00
-- url     : https://prove2.me/theorems/225a6794-448e-59ff-821f-8ee79da183ce
-- title:
--   Eisenstein norm direction for a positive integral modulus
-- statement:
--   Let N(r,s)=r²+rs+s². If d>0, d divides N(m,n), and gcd(d,m,n)=1, there exist integers r,s,t with N(r,s)=d, d dividing m−tr and n−ts, and d,s coprime. Composite moduli and prime powers are included.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/EisensteinNorm.lean#L359-L401

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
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
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm

set_option autoImplicit false

/-!
# The Eisenstein norm and congruence direction

The kernel of evaluation at a root of X² + X + 1 modulo d has an element
of least positive norm. Euclidean division shows that this element
generates the kernel. The determinant of two particular multiples gives
the exact norm d without a separate finite-index computation.
-/

namespace FourCubes
namespace Eisenstein







































































/-- The norm lemma of the preprint, for every positive modulus, including
composite moduli and prime powers. Congruences are oriented as divisibilities
to allow their direct use in integer reconstruction. -/
theorem exists_norm_direction_minimum {d m n : ℤ} (hd : 0 < d)
    (hdiv : d ∣ norm m n) (hprim : igcd3 d m n = 1) :
    ∃ r s t : ℤ, norm r s = d ∧ d ∣ m-t*r ∧ d ∣ n-t*s ∧ IsCoprime d s := by sorry

end Eisenstein
end FourCubes
