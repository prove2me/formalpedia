-- Prove2me | Theorems.hex_03.hex_90.Thm_Nikodym_LowerBound_IsHomogeneous_mem_pow_idealOfVars
-- name    : Nikodym.LowerBound.IsHomogeneous.mem_pow_idealOfVars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:12:19.03517+00:00
-- url     : https://prove2.me/theorems/039049dc-1735-4d9c-8217-6e20a4d93b15
-- title:
--   Is Homogeneous: mem pow ideal Of Vars
-- statement:
--   Blueprint A02.h, auxiliary: a form of degree `t` lies in `𝔪 ^ t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L91-L97
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L91-L97

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ R : Type*} [CommSemiring R]

theorem Nikodym.LowerBound.IsHomogeneous.mem_pow_idealOfVars {F : MvPolynomial σ R} {t : ℕ} (hF : F.IsHomogeneous t) :
    F ∈ idealOfVars σ R ^ t := by sorry
