-- Prove2me | Theorems.hex_17.hex_38.Thm_Nikodym_LowerBound_algebraMap_det_eq_norm
-- name    : Nikodym.LowerBound.algebraMap_det_eq_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:02:35.808243+00:00
-- url     : https://prove2.me/theorems/1738371c-3078-579e-8610-5a811d5ee02b
-- title:
--   Lower Bound: algebra Map det eq norm
-- statement:
--   Node A08 (step 4): **the determinant of the matrix of `u` is the norm of `u`.** If the images
--   of `r : ι → R` form a `Frac S`-basis of `Frac R` and `u * r j = ∑ i, A i j • r i`, then
--   `algebraMap S (Frac S) A.det = Algebra.norm (Frac S) (algebraMap R (Frac R) u)`. (The algebra
--   structure of `Frac R` over `Frac S` is an instance argument, as in `GradedNorm.lean`; it is
--   `FractionRing.liftAlgebra` in the application.)
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L122-L139
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean#L122-L139

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
  [Algebra (FractionRing S) (FractionRing R)] [IsScalarTower S (FractionRing S) (FractionRing R)]

theorem Nikodym.LowerBound.algebraMap_det_eq_norm {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → R}
    (b : Module.Basis ι (FractionRing S) (FractionRing R))
    (hb : ∀ i, b i = algebraMap R (FractionRing R) (r i)) {u : R} {A : Matrix ι ι S}
    (hA : ∀ j, u * r j = ∑ i, A i j • r i) :
    algebraMap S (FractionRing S) A.det =
      Algebra.norm (FractionRing S) (algebraMap R (FractionRing R) u) := by sorry
