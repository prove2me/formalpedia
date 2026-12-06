-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.sourceClockIndependentInfimumLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T04:52:40.66651+00:00
-- url     : https://prove2.me/submissions/eeb87643-c1dc-41fe-a33e-65ff5e18607c

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Theorems.hex_ff.hex_34.Thm_Kyprianou_Ch09_McKean_compactAndDriftPathBounds
import Theorems.hex_86.hex_dd.Thm_Kyprianou_Ch09_AppellLane_outerLawOfMonotoneObservation

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal ENNReal
set_option autoImplicit false

/-- At positive rates the killed-infimum exponential transform is
independent of the representation of the exponential clock, retaining
the actual path and corresponding joint-product measure. -/
theorem solution {Ω E A : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν] (μ : Measure A) [IsProbabilityMeasure μ]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (q : ℝ) (hq : 0 < q) (hX : SourceModel P X F)
    (e : E → WithTop ℝ≥0) (he : AEMeasurable e ν) (hd : McKeanDomain P ν X q e)
    (e' : A → WithTop ℝ≥0) (he' : AEMeasurable e' μ) (hd' : McKeanDomain P μ X q e') :
    ∀ b : ℝ, (∫ p : Ω × E, Real.exp (b*pathInfAt X (e p.2) p.1) ∂P.prod ν) =
      (∫ p : Ω × A, Real.exp (b*pathInfAt X (e' p.2) p.1) ∂P.prod μ) := by
  let G := fun w r => -pathInfAt X r w
  have hM : ∀ᵐ w ∂P, Monotone (fun t : ℝ≥0 => G w t) := by
    filter_upwards [hX.1.cadlag_ae] with w hw
    let f := fun t => X t w
    have hB := (Kyprianou.Ch09.McKean.compactAndDriftPathBounds f
      (fun t => (hw t).1) (fun t => (hw t).2)).1
    intro a b hab
    have hSet (t : ℝ≥0) : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Icc 0 t := by
      ext s
      exact WithTop.coe_le_coe.trans (Iff.intro (fun h => ⟨zero_le,h⟩) And.right)
    change -sInf (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (a : WithTop ℝ≥0)}) ≤
      -sInf (f '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (b : WithTop ℝ≥0)})
    rw [hSet,hSet,neg_le_neg_iff]
    exact csInf_le_csInf (hB b).1 ⟨f 0,0,⟨le_rfl,zero_le⟩,rfl⟩
      (image_mono (Icc_subset_Icc_right hab))
  have hed := hd.1.resolve_left (fun h => hq.ne' h.1)
  have heD := hd'.1.resolve_left (fun h => hq.ne' h.1)
  let Y := fun p : Ω × E => G p.1 (e p.2)
  let Y' := fun p : Ω × A => G p.1 (e' p.2)
  have hY : AEMeasurable Y (P.prod ν) :=
    (Kyprianou.Ch09.McKean.mckeanActualKilledInfimum P ν F X e q 1 hX he zero_lt_one hd).1.neg
  have hY' : AEMeasurable Y' (P.prod μ) :=
    (Kyprianou.Ch09.McKean.mckeanActualKilledInfimum P μ F X e' q 1 hX he' zero_lt_one hd').1.neg
  have hMap : (P.prod ν).map Y = (P.prod μ).map Y' :=
    Kyprianou.Ch09.AppellLane.outerLawOfMonotoneObservation P ν μ q hq e e' hed.2 heD.2 G hM hY hY'
  intro b
  let R := fun v : ℝ => Real.exp (b * (-v))
  have hR : Measurable R := Real.measurable_exp.comp (measurable_const.mul measurable_neg)
  have ha := integral_map hY hR.aestronglyMeasurable
  have hb := integral_map hY' hR.aestronglyMeasurable
  rw [hMap] at ha
  simpa only [R,Y,Y',G,neg_neg] using ha.symm.trans hb
