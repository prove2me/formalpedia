-- Prove2me | Theorems.hex_0b.hex_91.Thm_FourCubes_Recovery_cubic_content_minimum
-- name    : FourCubes.Recovery.cubic_content_minimum
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-13T22:18:23.763267+00:00
-- url     : https://prove2.me/theorems/0b91f87f-3a6d-57b2-b747-68654b35f593
-- title:
--   Exact content of the auxiliary cubic
-- statement:
--   Let v=(a,b,c) be an integral triple with gcd(a,b,c)=1, h=a−b>0 and 3 not dividing h. The content of the auxiliary cubic evaluated at v equals d₁(v)d₂(v)d₃(v), and these three defined recovery factors are pairwise coprime.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/CommonFactor.lean#L321-L385

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Theorems.hex_9c.hex_5b.Thm_FourCubes_Recovery_d1_coprime_d2

set_option autoImplicit false

/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes
































namespace Quadruple











end Quadruple

namespace Recovery





































/-- Exact gcd, including prime-power multiplicities, and the pairwise coprimality
needed by the Chinese remainder step. -/
theorem cubic_content_minimum {v : Triple ℤ} (hprim : igcd3 v.a v.b v.c = 1)
    (hh : 0 < height v) (h3 : ¬ (3 : ℤ) ∣ height v) :
    (cubic v).content = d1 v * d2 v * d3 v ∧
    IsCoprime (d1 v) (d2 v) ∧ IsCoprime (d1 v) (d3 v) ∧ IsCoprime (d2 v) (d3 v) := by sorry

end Recovery
end FourCubes
