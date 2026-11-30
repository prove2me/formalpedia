-- Prove2me | Theorems.hex_30.hex_dc.Thm_Nikodym_LowerBound_proper_cut_of_infinite
-- name    : Nikodym.LowerBound.proper_cut_of_infinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:21.484146+00:00
-- url     : https://prove2.me/theorems/30dc4932-b992-5563-ac6f-623fb9573b3b
-- title:
--   Lower Bound: proper cut of infinite
-- statement:
--   Blueprint B03 (**affine proper cut**, over an infinite field, conditional on the A04′ facts
--   `hF : DegreeFacts K d`). For a prime `I` of quotient dimension `≥ 2` and `g ∉ I` of total degree
--   `≤ T` with `I + (g) ≠ P`, every minimal prime over `I + (g)` has positive degree, and the sum of
--   their degrees is at most `T · degree I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ProperCut.lean#L107-L184
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ProperCut.lean#L107-L184

import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Definitions.hex_f2.hex_5f.Def_Nikodym_LowerBound_Algebra_ProperCut
import Theorems.hex_47.hex_1e.Thm_Nikodym_LowerBound_finite_minimalPrimes_sup

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Polynomial Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
set_option linter.unusedVariables false
open scoped Classical

theorem Nikodym.LowerBound.proper_cut_of_infinite [Infinite K] (hF : DegreeFacts K d)
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] (hk : 2 ≤ quotDim I)
    (g : MvPolynomial (Fin d) K) (T : ℕ) (hg : g ∉ I) (hT : g.totalDegree ≤ T)
    (hne : I ⊔ Ideal.span {g} ≠ ⊤) :
    (∀ J ∈ (I ⊔ Ideal.span {g}).minimalPrimes, 0 < degree J) ∧
    ∑ J ∈ (finite_minimalPrimes_sup K I g).toFinset, degree J ≤ T * degree I := by sorry
