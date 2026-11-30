-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertSignedIntensityRestrictionIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:27:57.022915+00:00
-- url     : https://prove2.me/submissions/06d45e00-4d7f-4e2e-9320-a851b118d96c

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Truncating the positive and reflected negative restrictions is exactly a signed region restriction. -/
theorem solution (nu : Measure Real) (e d : Real) (he : 0 < e) (hd : 0 < d)
    (t : ENNReal) :
    ((t • nu.restrict (Ioi (0 : Real))).restrict (Ici e)) +
      (((t • (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)).restrict (Ici d)).map
        (fun x : Real => -x)) =
      t • nu.restrict (Ici e ∪ Iic (-d)) := by
  have hm : Measurable (fun x : Real => -x) := measurable_neg
  have hp : (t • nu.restrict (Ioi (0 : Real))).restrict (Ici e) =
      t • nu.restrict (Ici e) := by
    rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset
      (show Ici e ⊆ Ioi (0 : Real) from fun x hx => he.trans_le hx)]
  have hn : (((t • (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)).restrict (Ici d)).map
        (fun x : Real => -x)) =
      t • nu.restrict (Iic (-d)) := by
    rw [Measure.restrict_smul,Measure.map_smul,Measure.restrict_map hm measurableSet_Ici,
      Measure.map_map hm hm]
    have hpre : (fun x : Real => -x) ⁻¹' Ici d = Iic (-d) := by
      ext x
      simp
    rw [hpre,Measure.restrict_restrict_of_subset
      (show Iic (-d) ⊆ Iio (0 : Real) from fun x hx => hx.trans_lt (neg_neg_of_pos hd))]
    simp [Function.comp_def]
  have hdis : Disjoint (Ici e) (Iic (-d)) := by
    exact disjoint_left.mpr fun x hx hy =>
      (not_le_of_gt ((neg_neg_of_pos hd).trans he)) (hx.trans hy)
  rw [hp,hn,← smul_add,Measure.restrict_union hdis measurableSet_Iic]
