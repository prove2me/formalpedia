-- Prove2me | Theorems.hex_2d.hex_de.Thm_Nikodym_LowerBound_mem_idealOfVars_of_isHomogeneous
-- name    : Nikodym.LowerBound.mem_idealOfVars_of_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:43.320716+00:00
-- url     : https://prove2.me/theorems/2dde62b2-4458-4596-8508-8d65d619a555
-- title:
--   Lower Bound: mem ideal Of Vars of is Homogeneous
-- statement:
--   Blueprint A02.b: a form of degree `t ≥ 1` lies in the ideal `𝔪 = (X i)_i` of the
--   variables.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L245-L250
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L245-L250

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem Nikodym.LowerBound.mem_idealOfVars_of_isHomogeneous {F : MvPolynomial σ K} {t : ℕ} (hF : F.IsHomogeneous t)
    (ht : 1 ≤ t) : F ∈ idealOfVars σ K := by sorry
