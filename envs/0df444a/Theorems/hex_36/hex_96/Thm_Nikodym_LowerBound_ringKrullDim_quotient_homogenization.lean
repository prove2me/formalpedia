-- Prove2me | Theorems.hex_36.hex_96.Thm_Nikodym_LowerBound_ringKrullDim_quotient_homogenization
-- name    : Nikodym.LowerBound.ringKrullDim_quotient_homogenization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:49.643591+00:00
-- url     : https://prove2.me/theorems/36966276-a83a-517d-848a-bf4a130361dd
-- title:
--   Lower Bound: ring Krull Dim quotient homogenization
-- statement:
--   Blueprint A05: for a prime `I`, `dim (P̂ ⧸ Iʰ) = dim (P ⧸ I) + 1`: the class of `X₀ - 1` is
--   a nonzero element of the domain `P̂ ⧸ Iʰ` generating the prime `dehom⁻¹(I) / Iʰ`, which is the
--   unique minimal prime over it, so A01 applies.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L419-L442
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Homogenization.lean#L419-L442

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.ringKrullDim_quotient_homogenization (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸ homogenization I) =
      ringKrullDim (MvPolynomial (Fin d) K ⧸ I) + 1 := by sorry
