-- Prove2me | solution 1 for Kyprianou.Ch06.geometricCountSurvivalWithInfinity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:16:25.114444+00:00
-- url     : https://prove2.me/submissions/c666812e-10d1-43fc-9fcd-33718e5ff46a

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.ENNReal.Real
open MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Omega → WithTop Nat) (hZ : Measurable Z)
    (rho : Real) (hrho : 0 < rho ∧ rho ≤ 1)
    (hpmf : ∀ n : Nat, P {w | Z w = (n : WithTop Nat)} =
        ENNReal.ofReal ((1-rho) * rho ^ n)) (n : Nat) :
    P {w | (n : WithTop Nat) ≤ Z w} = ENNReal.ofReal (rho ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hA : MeasurableSet {w | ((n+1 : Nat) : WithTop Nat) ≤ Z w} :=
      measurableSet_le measurable_const hZ
    have hB : MeasurableSet {w | Z w = (n : WithTop Nat)} :=
      measurableSet_eq_fun hZ measurable_const
    have hd : Disjoint {w | ((n+1 : Nat) : WithTop Nat) ≤ Z w}
        {w | Z w = (n : WithTop Nat)} := by
      rw [Set.disjoint_left]
      intro w hw hz
      change Z w = (n : WithTop Nat) at hz
      change ((n+1 : Nat) : WithTop Nat) ≤ Z w at hw
      rw [hz] at hw
      exact (Nat.not_succ_le_self n) (WithTop.coe_le_coe.mp hw)
    have hsplit : {w | (n : WithTop Nat) ≤ Z w} =
        {w | ((n+1 : Nat) : WithTop Nat) ≤ Z w} ∪
        {w | Z w = (n : WithTop Nat)} := by
      ext w
      change ((n : WithTop Nat) ≤ Z w) ↔
        ((n+1 : Nat) : WithTop Nat) ≤ Z w ∨ Z w = (n : WithTop Nat)
      cases h : Z w with
      | top => simp
      | coe k =>
        constructor
        · intro hk
          have hnk : n ≤ k := WithTop.coe_le_coe.mp hk
          by_cases he : n = k
          · exact Or.inr (congrArg (fun x : Nat => (x : WithTop Nat)) he.symm)
          · have hh : n + 1 ≤ k := by omega
            exact Or.inl (WithTop.coe_le_coe.mpr hh)
        · rintro (hk | hk)
          · exact WithTop.coe_le_coe.mpr
              (Nat.le_trans (Nat.le_succ n) (WithTop.coe_le_coe.mp hk))
          · rw [hk]
    rw [hsplit, measure_union hd hB, hpmf] at ih
    have hsum : ENNReal.ofReal (rho^(n+1)) +
        ENNReal.ofReal ((1-rho)*rho^n) = ENNReal.ofReal (rho^n) := by
      rw [← ENNReal.ofReal_add (pow_nonneg hrho.1.le _)
        (mul_nonneg (sub_nonneg.mpr hrho.2) (pow_nonneg hrho.1.le _))]
      congr 1
      rw [pow_succ]
      ring
    have hfin : ENNReal.ofReal ((1-rho)*rho^n) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact ENNReal.add_left_inj hfin |>.mp (ih.trans hsum.symm)
