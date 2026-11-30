-- Prove2me | Theorems.hex_40.hex_58.Thm_Nikodym_LowerBound_exists_basis_fractionRing_of_span_eq_top
-- name    : Nikodym.LowerBound.exists_basis_fractionRing_of_span_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:05:05.9543+00:00
-- url     : https://prove2.me/theorems/40584d8f-3b68-4dd2-854c-2560c9406f00
-- title:
--   Lower Bound: exists basis fraction Ring of span eq top
-- statement:
--   Blueprint A06′: **extracting a rational basis from a finite spanning family.** If `v : ι → R`
--   spans `R` over `S` (with `ι` finite), some subfamily `v ∘ a`, `a : Fin Δ → ι`, is `S`-linearly
--   independent and its image is a basis of `Frac R` over `Frac S`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L137-L161
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L137-L161

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
  [FaithfulSMul S R]
attribute [local instance] FractionRing.liftAlgebra

theorem Nikodym.LowerBound.exists_basis_fractionRing_of_span_eq_top {ι : Type*} [Finite ι] {v : ι → R}
    (hspan : Submodule.span S (Set.range v) = ⊤) :
    ∃ (Δ : ℕ) (a : Fin Δ → ι), LinearIndependent S (v ∘ a) ∧
      ∃ b : Module.Basis (Fin Δ) (FractionRing S) (FractionRing R),
        ∀ i, b i = algebraMap R (FractionRing R) (v (a i)) := by sorry
