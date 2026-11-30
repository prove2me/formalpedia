-- Prove2me | Theorems.hex_34.hex_1c.Thm_Nikodym_LowerBound_mem_normalizationGens
-- name    : Nikodym.LowerBound.mem_normalizationGens
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:14.447384+00:00
-- url     : https://prove2.me/theorems/341ce106-44a8-5e75-8619-60ae331a3342
-- title:
--   Lower Bound: mem normalization Gens
-- statement:
--   Blueprint B02(ii): membership in `normalizationGens`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L79-L91
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/ComponentDegree.lean#L79-L91

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}

theorem Nikodym.LowerBound.mem_normalizationGens {J : Ideal (MvPolynomial (Fin N) K)} {s : ℕ}
    {y : Fin s → MvPolynomial (Fin N) K} {r t : ℕ} {α : Fin s →₀ ℕ} {β : Fin N →₀ ℕ}
    (hβ : β.degree < r) (hαβ : α.degree + β.degree = t) :
    Ideal.Quotient.mk J (aeval y (monomial α (1 : K)) * monomial β 1) ∈
      normalizationGens J y r t := by sorry
