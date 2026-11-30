-- Prove2me | Theorems.hex_3a.hex_10.Thm_Nikodym_LowerBound_exists_conductor
-- name    : Nikodym.LowerBound.exists_conductor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:51.85734+00:00
-- url     : https://prove2.me/theorems/3a10bf2d-4f29-5c5c-a418-61df5e909a67
-- title:
--   Lower Bound: exists conductor
-- statement:
--   Blueprint A06′: **the conductor.** If `R` is module-finite over `S` and the images of
--   `r : Fin Δ → R` form a basis of `Frac R` over `Frac S`, there is `c ≠ 0` in `S` with
--   `c • x ∈ span S (range r)` for every `x : R`: write each of finitely many `S`-generators of `R` as a
--   `Frac S`-combination of the `r i` and clear the denominators.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L179-L217
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L179-L217

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
  [FaithfulSMul S R]
attribute [local instance] FractionRing.liftAlgebra

theorem Nikodym.LowerBound.exists_conductor [Module.Finite S R] {Δ : ℕ} {r : Fin Δ → R}
    (hb : ∃ b : Module.Basis (Fin Δ) (FractionRing S) (FractionRing R),
      ∀ i, b i = algebraMap R (FractionRing R) (r i)) :
    ∃ c : S, c ≠ 0 ∧ ∀ x : R, c • x ∈ Submodule.span S (Set.range r) := by sorry
