-- Prove2me | Theorems.hex_31.hex_5f.Thm_heavyRuinJointNumeratorFromQuintuplePotentialsV1
-- name    : heavyRuinJointNumeratorFromQuintuplePotentialsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:48:55.095155+00:00
-- url     : https://prove2.me/theorems/315fac0c-1dbb-5e05-8dc2-503467d66074
-- title:
--   Positive joint ruin rectangles when descending height potential is Lebesgue
-- statement:
--   If the descending height potential is a constant multiple of Lebesgue measure on the nonnegative half-line, the quintuple jump law reduces the overshoot and pre-jump rectangle to an integrated Lévy tail times the finite-barrier ascending height mass.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.16(ii)

import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Tactic.Linarith
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch07

theorem heavyRuinJointNumeratorFromQuintuplePotentialsV1
    {W : Type} [MeasurableSpace W] (P : Measure W)
    (X Xleft : NNReal → W → Real) (Pi : Measure Real)
    (U Uhat : Measure (NNReal × Real)) (c : ENNReal)
    (hMap : Uhat.map Prod.snd = c • ((volume : Measure Real).restrict (Ici 0)))
    (hZero : ∀ᵐ w ∂P, X 0 w = 0)
    (hTail : ∀ z : Real, 0 < z → Pi (Ioi z) ≠ ⊤)
    (hQ : ∀ x a b : Real, 0 < x → 0 < a → 0 < b →
        P {w | let death : W → WithTop NNReal := fun _ => ⊤
          let tau := Kyprianou.Ch05.passageFiniteTime X death x w
          let g := lastMaximumContactBeforeUpcrossing X x w
          let high := maximumBeforeUpcrossing X x w
          Kyprianou.Ch05.PassageFinite X death x w ∧
          tau-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
          X tau w-x ∈ Ioi a ∧ x-Xleft tau w ∈ Ioi (x+b) ∧
          x-high ∈ Icc (0:Real) x} =
        ∫⁻ sh : NNReal × Real in {sh | 0 ≤ sh.2 ∧ sh.2 ≤ x},
          ∫⁻ tz : NNReal × Real in {tz | 0 ≤ tz.2},
          (if x-sh.2+tz.2 ∈ Ioi (x+b) then
            Pi {z : Real | 0 < z-(x-sh.2+tz.2) ∧ z-(x-sh.2+tz.2) ∈ Ioi a}
            else 0) ∂Uhat ∂U) :
    ∀ x alpha u v : Real, 0 < x → 0 < alpha → 0 < u → 0 < v →
    let lifetime : W → WithTop NNReal := fun _ => ⊤
    (P {w | Kyprianou.Ch05.PassageFinite X lifetime x w ∧
          u < Kyprianou.Ch05.passageOvershoot X lifetime x w / (x/alpha) ∧
          v < (-Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x w) w) / (x/alpha)}).toReal =
      (c.toReal * ((U.map Prod.snd) (Icc 0 x)).toReal) *
        (∫ z : Real in Ioi (x+u*(x/alpha)+v*(x/alpha)), (Pi (Ioi z)).toReal) := by sorry
